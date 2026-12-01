import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115660_aux

open PEqualNP.CircuitLowerBounds

abbrev W := BitVec 16

def sources : List W := [43690, 52428, 61680, 65280]
def goal : W := 61152
def key (x : Fin 4 → Bool) : ℕ := ∑ i : Fin 4, if x i then 2 ^ (i : ℕ) else 0
def assignment (n : Fin 16) (i : Fin 4) : Bool := n.val.testBit i.val
def rd (n : Fin 16) (w : W) : Bool := w.getLsbD n.val

lemma key_assignment : ∀ n : Fin 16, key (assignment n) = n.val := by decide +kernel
lemma read_sources : ∀ n : Fin 16, sources.map (rd n) = List.ofFn (assignment n) := by
  decide +kernel
lemma read_goal : ∀ n : Fin 16, rd n goal = Nat.testBit 61152 n.val := by decide +kernel
lemma read_top : ∀ n : Fin 16, rd n 65535 = true := by decide +kernel

lemma all_inputs {p : (Fin 4 → Bool) → Prop}
    (h : ∀ a b c d : Bool, p (![a, b, c, d])) (x : Fin 4 → Bool) : p x := by
  have hx : (![x 0, x 1, x 2, x 3] : Fin 4 → Bool) = x := by
    funext i
    fin_cases i <;> rfl
  simpa only [hx] using h (x 0) (x 1) (x 2) (x 3)

def valid (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def table (w : List W) (g : Gate) : W :=
  match g.op, g.inputs with
  | .and, [] => 65535
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => 65535
  | .not, i :: _ => ~~~(w.getD i 0)
  | _, _ => 0

def step (w : List W) (g : Gate) : List W := w ++ [table w g]

lemma rd_get (n : Fin 16) (w : List W) (i : ℕ) :
    rd n (w.getD i 0) = (w.map (rd n)).getD i false := by
  induction w generalizing i with
  | nil => simp [rd, List.getD]
  | cons a w ih => cases i with
    | zero => rfl
    | succ i => exact ih i

lemma read_table (n : Fin 16) (w : List W) (g : Gate) (hg : valid g) :
    rd n (table w g) = g.op.eval (g.inputs.map fun i => (w.map (rd n)).getD i false) := by
  rcases g with ⟨op, l⟩
  rcases hg with ⟨h, hl⟩
  change op = .and ∨ op = .or ∨ op = .not at h
  change l.length ≤ 2 at hl
  have hand (a b : W) : rd n (a &&& b) = (rd n a && rd n b) := by
    exact BitVec.getLsbD_and
  have hor (a b : W) : rd n (a ||| b) = (rd n a || rd n b) := by
    exact BitVec.getLsbD_or
  have hn (a : W) : rd n (~~~a) = !(rd n a) := by simp [rd, n.isLt]
  have hzero : rd n 0 = false := by simp [rd]
  rcases h with rfl | rfl | rfl <;>
    rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩ <;>
    simp only [table, GateOp.eval, List.map_nil, List.map_cons, List.all_nil, List.all_cons,
      List.any_nil, List.any_cons, List.headD_nil, List.headD_cons, id_eq, Bool.and_true,
      Bool.or_false, Bool.not_false, hand, hor, hn, rd_get, read_top, hzero] <;>
    simp at hl

lemma read_run (n : Fin 16) (gs : List Gate) (w : List W)
    (h : ∀ g ∈ gs, valid g) :
    (gs.foldl step w).map (rd n) =
      gs.foldl (fun av g => av ++ [g.op.eval (g.inputs.map fun i => av.getD i false)])
        (w.map (rd n)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    simp [step, read_table n w g (h g (by simp))]

lemma eq_goal (gs : List Gate) (o : ℕ) (h : ∀ g ∈ gs, valid g)
    (hc : ∀ x : Fin 4 → Bool,
        Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Nat.testBit 61152 (key x)) :
    (gs.foldl step sources).getD o 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let n : Fin 16 := ⟨i, hi⟩
  change rd n ((gs.foldl step sources).getD o 0) = rd n goal
  rw [rd_get, read_run n gs sources h, read_sources]
  change Circuit.eval ⟨gs, o⟩ (List.ofFn (assignment n)) = rd n goal
  rw [hc, key_assignment, read_goal]

def cost (g : Gate) : ℕ := match g.op with
  | .not => 1
  | _ => 0

def ncost : List Gate → ℕ
  | [] => 0
  | g :: gs => cost g + ncost gs

lemma cost_not (g : Gate) (h : g.op = .not) : cost g = 1 := by simp [cost, h]
lemma cost_other (g : Gate) (h : g.op ≠ .not) : cost g = 0 := by
  cases e : g.op <;> simp_all [cost]

lemma ncost_zero (gs : List Gate) (h : ∀ g ∈ gs, g.op ≠ .not) : ncost gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [ncost, cost_other g (h g (by simp)),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

lemma ncost_one (gs : List Gate)
    (h : ∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j) :
    ncost gs ≤ 1 := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    have ht (i j : Fin gs.length) (hi : (gs.get i).op = .not)
        (hj : (gs.get j).op = .not) : i = j := by
      have e := h i.succ j.succ hi hj
      exact Fin.succ_inj.mp e
    by_cases hn : g.op = .not
    · have hzero : ncost gs = 0 := by
        apply ncost_zero
        intro a ha hnot
        obtain ⟨i, hi⟩ := List.get_of_mem ha
        have e := h ⟨0, by simp⟩ i.succ hn (by change (gs.get i).op = .not; rw [hi]; exact hnot)
        have ev := congrArg Fin.val e
        simp at ev
      simp [ncost, cost_not g hn, hzero]
    · simpa [ncost, cost_other g hn] using ih ht

def binary : List W → List W
  | [] => []
  | a :: as => as.flatMap (fun b => [a &&& b, a ||| b]) ++ binary as

lemma mem_binary (av : List W) (a b : W) (ha : a ∈ av) (hb : b ∈ av) :
    (a &&& b ∈ av ∨ a &&& b ∈ binary av) ∧
      (a ||| b ∈ av ∨ a ||| b ∈ binary av) := by
  induction av with
  | nil => simp at ha
  | cons c av ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · simp
    · have h : [a &&& b, a ||| b] ⊆ av.flatMap (fun z => [a &&& z, a ||| z]) := by
        intro z hz
        exact List.mem_flatMap.mpr ⟨b, hb', hz⟩
      exact ⟨.inr (List.mem_append_left _ (h (by simp))),
        .inr (List.mem_append_left _ (h (by simp)))⟩
    · have h : [b &&& a, b ||| a] ⊆ av.flatMap (fun z => [b &&& z, b ||| z]) := by
        intro z hz
        exact List.mem_flatMap.mpr ⟨a, ha', hz⟩
      rw [BitVec.and_comm a b, BitVec.or_comm a b]
      exact ⟨.inr (List.mem_append_left _ (h (by simp))),
        .inr (List.mem_append_left _ (h (by simp)))⟩
    · obtain ⟨h₁, h₂⟩ := ih ha' hb'
      refine ⟨h₁.imp (List.mem_cons_of_mem _) (List.mem_append_right _),
        h₂.imp (List.mem_cons_of_mem _) (List.mem_append_right _)⟩

lemma read_available (ws av : List W) (sub : ws ⊆ av) (h0 : (0 : W) ∈ av) (i : ℕ) :
    ws.getD i 0 ∈ av := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => exact h0
  | some a => exact sub (List.mem_of_getElem? h)

lemma table_choice (ws av : List W) (sub : ws ⊆ av) (h0 : (0 : W) ∈ av)
    (h1 : (65535 : W) ∈ av) (g : Gate) (hg : valid g) :
    table ws g ∈ av ∨ table ws g ∈ binary av ∨
      (g.op = .not ∧ ∃ a ∈ av, table ws g = ~~~a) := by
  rcases g with ⟨op, l⟩
  rcases hg with ⟨h, _⟩
  change op = .and ∨ op = .or ∨ op = .not at h
  have hav := read_available ws av sub h0
  rcases h with rfl | rfl | rfl
  · rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
    · exact .inl h1
    · exact .inl (hav i)
    · exact (mem_binary av _ _ (hav i) (hav j)).1.imp_right Or.inl
  · rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
    · exact .inl h0
    · exact .inl (hav i)
    · exact (mem_binary av _ _ (hav i) (hav j)).2.imp_right Or.inl
  · rcases l with _ | ⟨i, l⟩
    · exact .inl h1
    · exact .inr (.inr ⟨rfl, _, hav i, rfl⟩)

def search : ℕ → ℕ → List W → Bool
  | 0, _, av => av.contains goal
  | k + 1, b, av =>
    av.contains goal ||
      (binary av).any (fun z => !av.contains z && search k b (z :: av)) ||
      (decide (b ≠ 0) && av.any (fun a => let z := ~~~a
        !av.contains z && search k (b - 1) (z :: av)))

lemma search_sound (gs : List Gate) (ws av : List W) (k b : ℕ)
    (sub : ws ⊆ av) (h0 : (0 : W) ∈ av) (h1 : (65535 : W) ∈ av)
    (hk : gs.length ≤ k) (hb : ncost gs ≤ b) (hg : ∀ g ∈ gs, valid g)
    (hout : goal ∈ gs.foldl step ws ∨ goal = 0) : search k b av = true := by
  induction gs generalizing ws av k b with
  | nil =>
    have hm : goal ∈ av := hout.elim (fun h => sub h) (fun e => e.symm ▸ h0)
    cases k <;> simp [search, hm]
  | cons g gs ih =>
    let z := table ws g
    have ht : ∀ a ∈ gs, valid a := fun a ha => hg a (List.mem_cons_of_mem _ ha)
    have hv := hg g (by simp)
    change goal ∈ gs.foldl step (ws ++ [z]) ∨ goal = 0 at hout
    have hlen : gs.length + 1 ≤ k := hk
    have hc : cost g + ncost gs ≤ b := hb
    have hz (av' : List W) (hs : av ⊆ av') (hm : z ∈ av') : ws ++ [z] ⊆ av' := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hs (sub ha)
      · simpa using (List.mem_singleton.mp ha).symm ▸ hm
    by_cases hm : z ∈ av
    · exact ih _ _ _ _ (hz av (fun _ h => h) hm) h0 h1 (by omega) (by omega) ht hout
    have hsub : av ⊆ z :: av := fun _ h => List.mem_cons_of_mem _ h
    have hc' : ws ++ [z] ⊆ z :: av := hz _ hsub (by simp)
    have hchoice := (table_choice ws av sub h0 h1 g hv).resolve_left hm
    cases k with
    | zero => omega
    | succ k =>
      have hlen' : gs.length ≤ k := by omega
      rcases hchoice with hbin | ⟨hn, a, ha, he⟩
      · have tail := ih _ _ k b hc' (hsub h0) (hsub h1) hlen' (by omega) ht hout
        have hy : (binary av).any (fun u => !av.contains u && search k b (u :: av)) = true := by
          rw [List.any_eq_true]
          exact ⟨z, hbin, by simp [hm, tail]⟩
        simp only [search, hy, Bool.or_true, Bool.true_or]
      · have he' : z = ~~~a := he
        have hc1 := cost_not g hn
        have tail := ih _ _ k (b - 1) hc' (hsub h0) (hsub h1) hlen' (by omega) ht hout
        have hpos : b ≠ 0 := by omega
        have hp : decide (b ≠ 0) = true := decide_eq_true hpos
        have hy : av.any (fun u => let v := ~~~u
            !av.contains v && search k (b - 1) (v :: av)) = true := by
          rw [List.any_eq_true]
          exact ⟨a, ha, by simp [← he', hm, tail]⟩
        simp only [search, hp, hy, Bool.true_and, Bool.or_true]

def base : List W := 0 :: 65535 :: sources

lemma contradiction_of_small (gs : List Gate) (o k : ℕ)
    (hv : ∀ g ∈ gs, valid g) (hc : ncost gs ≤ 1)
    (he : ∀ x : Fin 4 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Nat.testBit 61152 (key x))
    (hk : gs.length ≤ k) (hf : search k 1 base = false) : False := by
  have hsub : sources ⊆ base := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have hs : search k 1 base = true := by
    apply search_sound gs sources base k 1 hsub (by simp [base]) (by simp [base]) hk hc hv
    have e := eq_goal gs o hv he
    rw [← e, List.getD_eq_getElem?_getD]
    cases h : (gs.foldl step sources)[o]? with
    | none => exact .inr rfl
    | some a => exact .inl (List.mem_of_getElem? h)
  rw [hf] at hs
  cases hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma certificate : search 2 1 base = false := by
  decide +kernel

def witness : List Gate := [⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩]
def output : ℕ := 6

lemma witness_valid : ∀ g ∈ witness, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

lemma witness_eval (x : Fin 4 → Bool) :
    Circuit.eval ⟨witness, output⟩ (List.ofFn x) = Nat.testBit 61152 (key x) := by
  apply all_inputs _ x
  decide +kernel

end PEqualNP.Outside.L_meta_115660_aux


theorem PEqualNP.Outside.L_meta_115660 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 4 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 61152 (∑ i : Fin 4, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 4 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 61152 (∑ i : Fin 4, if x i then 2 ^ (i : ℕ) else 0) := by
  open PEqualNP.Outside.L_meta_115660_aux in
  intro gates o hv hnot he
  refine ⟨witness, output, witness_valid, ?_, witness_eval⟩
  have hs : 3 ≤ gates.length := by
    by_contra hn
    exact contradiction_of_small gates o 2 hv (ncost_one gates hnot) he (by omega) certificate
  exact hs
