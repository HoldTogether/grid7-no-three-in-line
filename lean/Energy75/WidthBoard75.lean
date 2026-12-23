-- EN | Finite counting tools for grouping grid points by a bounded integer-valued function.
import Direct75
namespace Grid7.Direct.Width
set_option maxHeartbeats 6200000
set_option maxRecDepth 40000
set_option Elab.async false

abbrev D := Fin 7

def cash (s : Sites) (f : Point → Nat) : Nat := (s.map f).sum
def cells (s : Sites) (f : Point → Nat) (i : Nat) := s.filter fun p=>decide (f p=i)
def thin (s : Sites) (f : Point → Nat) := ∀ i, (cells s f i).length≤2

theorem short {s : Sites} (ok : Legal s)
    (h : ∀ p∈s, ∀ q∈s, ∀ r∈s, Collinear p q r) : s.length≤2 := by
  match s with
  | [] | [_] | [_,_] => simp
  | p::q::r::t =>
    have a:=List.nodup_cons.mp ok.1
    have b:=List.nodup_cons.mp a.2
    have pq : p≠q := fun e=>a.1 (by rw [e]; simp)
    have pr : p≠r := fun e=>a.1 (by rw [e]; simp)
    have qr : q≠r := fun e=>b.1 (by rw [e]; simp)
    exact False.elim (ok.2 p (by simp) q (by simp) r (by simp) pq pr qr
      (h p (by simp) q (by simp) r (by simp)))

theorem thinOf {s : Sites} (ok : Legal s) {f : Point → Nat}
    (line : ∀ p∈s, ∀ q∈s, ∀ r∈s, f p=f q → f q=f r → Collinear p q r) :
    thin s f := by
  intro i
  apply short (ok.filter _)
  intro p a q b r c
  simp only [List.mem_filter,decide_eq_true_eq] at a b c
  exact line p a.1 q b.1 r c.1 (a.2.trans b.2.symm) (b.2.trans c.2.symm)

def fee (w : List Nat) (x : Nat) := (w.filter (·==x)).length

theorem paid {s : Sites} {f : Point → Nat} (w : List Nat) (h : thin s f) :
    cash s (fun p=>fee w (f p)) ≤ 2*w.length := by
  induction w with
  | nil => induction s with
    | nil => exact Nat.le_refl _
    | cons p s ih =>
      simp only [cash,List.map_cons,List.sum_cons,fee,List.filter_nil,List.length_nil,Nat.zero_add]
      exact ih (fun j=>by
        have a:=h j
        unfold cells at *
        rw [List.filter_cons] at a
        split at a
        · simp only [List.length_cons] at a
          omega
        · exact a)
  | cons j w ih =>
    have eq (r : Sites) :
        cash r (fun p=>fee (j::w) (f p)) =
        (cells r f j).length + cash r (fun p=>fee w (f p)) := by
      induction r with
      | nil => rfl
      | cons p r a =>
        simp only [cash,List.map_cons,List.sum_cons,fee,cells,List.filter_cons,
          beq_iff_eq,decide_eq_true_eq] at *
        by_cases e : f p=j
        · simp only [e,↓reduceIte,List.length_cons] at *
          omega
        · simp only [e,Ne.symm e,↓reduceIte] at *
          omega
    rw [eq,List.length_cons]
    have t:=h j
    omega

def axis : List Nat := [0,6]
def evenLines : List Nat := [2,2,4,4,4,6,6,6,6,8,8,8,10,10]
def oddLines : List Nat := [3,5,5,7,7,9]

def plus (a b : D) := a.val+b.val
def diff (a b : D) := a.val+6-b.val

theorem evenCharge : ∀ a b : D, plus a b%2=0 →
    6≤fee axis a.val+fee axis b.val+fee evenLines (plus a b)+fee evenLines (diff a b) := by
  decide +kernel
theorem oddCharge : ∀ a b : D, plus a b%2=1 →
    3≤fee axis a.val+fee axis b.val+fee oddLines (plus a b)+fee oddLines (diff a b) := by
  decide +kernel

theorem charges {s : Sites} (a b c d : Point → Nat) (k : Nat)
    (h : ∀ p∈s, k≤a p+b p+c p+d p) :
    k*s.length≤cash s a+cash s b+cash s c+cash s d := by
  induction s with
  | nil => simp [cash]
  | cons p r ih =>
    have t:=ih (fun x hx=>h x (.tail _ hx))
    have u:=h p (.head _)
    simp only [List.length_cons,Nat.mul_succ,cash,List.map_cons,List.sum_cons] at t ⊢
    omega

theorem checker {s : Sites} (a b : Point → D) (e : Nat)
    (same : ∀ p∈s, plus (a p) (b p)%2=e)
    (ha : thin s (fun p=>(a p).val)) (hb : thin s (fun p=>(b p).val))
    (hp : thin s fun p=>plus (a p) (b p)) (hd : thin s fun p=>diff (a p) (b p)) :
    s.length ≤ 10 := by
  have i:=paid axis ha
  have j:=paid axis hb
  change _≤2*2 at i j
  by_cases z : e=0
  · have u:=paid evenLines hp
    have v:=paid evenLines hd
    change _≤2*14 at u v
    have t:=charges (s:=s) (fun p=>fee axis (a p).val) (fun p=>fee axis (b p).val)
      (fun p=>fee evenLines (plus (a p) (b p))) (fun p=>fee evenLines (diff (a p) (b p)))
      6 (fun p h=>evenCharge _ _ ((same _ h).trans z))
    omega
  have u:=paid oddLines hp
  have v:=paid oddLines hd
  change _≤2*6 at u v
  have t:=charges (s:=s) (fun p=>fee axis (a p).val) (fun p=>fee axis (b p).val)
    (fun p=>fee oddLines (plus (a p) (b p))) (fun p=>fee oddLines (diff (a p) (b p)))
    3 (fun p h=>oddCharge _ _ (by have q:=same p h; omega))
  omega

#print axioms thinOf
#print axioms checker
end Grid7.Direct.Width
