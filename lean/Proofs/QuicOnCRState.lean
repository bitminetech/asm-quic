import Proofs.QuicOnCRPolicy
import Proofs.QuicOnCRSignature

namespace Quic.OnCR
open EthLib.Networking.Quic.Tls Wire

def offered (e : Extension) := e.kind.val == 13
def permitted (e : Extension) := Handshake.allowedExtension .certificateRequest e.kind
def kinds (xs : List Extension) := xs.map Extension.kind

def selected : Option Extension → Nat
  | some e => schemes e
  | none => missing

/-- A trailing fragment takes precedence over context and placement errors,
but ETHLIB detects a duplicate before checking exact consumption. -/
def pending (trailing empty : Bool) (xs : List Extension) : Nat :=
  if uniqueExtensions xs then
    if trailing then 1
    else if xs.all permitted && empty then selected (xs.find? offered) else illegal
  else illegal

def finish (v : Nat) := if v = 1 then malformed else v

def advance (v : Nat) (seen : Bool) (e : Extension) :=
  if v = illegal then illegal
  else if seen then illegal
  else if v = 1 then 1
  else if e.kind.val = 13 then schemes e
  else if forbidden e.kind.val then illegal else v

theorem selected_ne (x : Option Extension) : selected x ≠ 1 ∧ selected x ≠ illegal := by
  cases x with
  | none => decide
  | some e =>
    simp only [selected, schemes]
    split <;> try split
    all_goals decide

theorem unique_snoc (xs : List Extension) (e : Extension) :
    uniqueExtensions (xs ++ [e]) =
      (uniqueExtensions xs && !(kinds xs).contains e.kind) := by
  rw [Bool.eq_iff_iff]
  simp [uniqueExtensions_iff, kinds, List.nodup_append]

theorem pending_append (t c : Bool) (xs : List Extension) (e : Extension) :
    pending t c (xs ++ [e]) =
      advance (pending t c xs) ((kinds xs).contains e.kind) e := by
  have hs := selected_ne (xs.find? offered)
  have absent : (kinds xs).contains e.kind = false → e.kind.val = 13 →
      xs.find? offered = none := by
    intro hn ht
    have no : e.kind ∉ kinds xs := by
      intro hm
      have he := List.contains_iff_mem.mpr hm
      exact Bool.false_ne_true (hn.symm.trans he)
    rw [List.find?_eq_none]
    intro y hy
    simp only [offered, beq_iff_eq]
    exact fun h => no (List.mem_map.mpr ⟨y, hy, Fin.ext (h.trans ht.symm)⟩)
  have hu := unique_snoc xs e
  unfold pending advance
  rw [hu, List.all_append, List.find?_append]
  cases u : uniqueExtensions xs
  · simp
  cases seen : (kinds xs).contains e.kind
  case true => simp
  cases t
  case true => simp [illegal]
  cases valid : xs.all permitted && c
  case false =>
    have bad : (xs.all permitted && [e].all permitted && c) = false := by
      cases c <;> cases hx : xs.all permitted <;> simp [hx] at valid ⊢
    rw [bad]
    simp
  have good := Bool.and_eq_true_iff.mp valid
  simp only [good.1, good.2, Bool.true_and, Bool.and_true, Bool.not_false, if_true,
    Bool.false_eq_true, if_false, hs.1, hs.2, List.all_cons, List.all_nil]
  by_cases h : e.kind.val = 13
  · have ha := absent seen h
    have ok : permitted e = true := by
      unfold permitted
      rw [placement, h]
      decide
    simp [ok, ha, h, offered, selected]
  · have no : offered e = false := by simp [offered, h]
    simp only [List.find?_cons, no, if_false, List.find?_nil,
      Option.or_none, h, permitted, placement]
    cases forbidden e.kind.val <;> simp

end Quic.OnCR
