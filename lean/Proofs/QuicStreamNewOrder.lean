import Proofs.QuicStreamNewBorrow

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.HeapFree (applyWrites)

variable {prof : Profile} {p : Buffers} {mem m t : Bytes} {l : Layout} {v w x : Address}
  {pick : Option Nat}


/-- Both stores on ARM64 STP are modeled, and x86 commits its send
    window before the three receive-side fields. The head is last. -/
def body (x86 : Bool) (l : Layout) (m r : Bytes) (i : Nat) : List Write :=
  let s := l.base.slot i
  let q := decode r
  let send : Write := ⟨s + 120, 8, credit l m q⟩
  let flags : Write := ⟨s + 48, 8, if q.pending then 3 else 2⟩
  let finalSize : Write := ⟨s + 328, 8, noBlock⟩
  let receive : Write := ⟨s + 336, 8, readLE m 128 8⟩
  [⟨s + 8, 8, l.owner⟩, ⟨s + 16, 8, readLE m l.base.conn 4⟩,
   ⟨s + 32, 8, q.id⟩, ⟨s + 40, 8, q.tag⟩] ++
  (if x86 then [send, flags, finalSize, receive] else [flags, finalSize, receive, send]) ++
  [⟨s + 24, 8, readLE m l.base.root 8⟩]

def staged (x86 : Bool) (l : Layout) (m r : Bytes) (i : Nat) :=
  applyWrites (body x86 l m r i) (reserve l m i)

private theorem byte_written (s : Bytes) {ws : List Write} {w : Write}
    (hit : w ∈ ws) (same : ∀ x ∈ ws, Carve.apart w x ∨ w = x)
    {a : Nat} (inside : w.offset ≤ a ∧ a < w.offset + w.width) :
    applyWrites ws s a = (EthLib.Base.ByteOrder.toLE w.width w.value).getD (a-w.offset) 0 := by
  have write (b : Bytes) : w.apply b a =
      (EthLib.Base.ByteOrder.toLE w.width w.value).getD (a-w.offset) 0 := by
    simp [Write.apply,inside]
  induction ws generalizing s with
  | nil => cases hit
  | cons y ys ih =>
    have rest := fun x (hx : x ∈ ys) => same x (List.mem_cons_of_mem y hx)
    change applyWrites ys (y.apply s) a = _
    by_cases found : w ∈ ys
    · exact ih _ found rest
    have eq := (List.mem_cons.mp hit).resolve_right found
    subst y
    unfold applyWrites
    rw [writes_frame _ _ a, write]
    intro x hx
    have apart := (rest x hx).resolve_right (fun eq => found (eq ▸ hx))
    unfold Carve.apart at apart
    omega

theorem reordered {s : Bytes} {ws xs : List Write} (ok : ws.Pairwise Carve.apart)
    (same : ∀ w, w ∈ xs ↔ w ∈ ws) : applyWrites xs s = applyWrites ws s := by
  funext a
  by_cases h : ∃ w ∈ ws, w.offset ≤ a ∧ a < w.offset + w.width
  · obtain ⟨w, hw, bounds⟩ := h
    have sep := preserved ok hw
    exact (byte_written s ((same w).mpr hw) (fun x hx => sep x ((same x).mp hx)) bounds).trans
      (byte_written s hw sep bounds).symm
  · have away (w : Write) (hw : w ∈ ws) : a < w.offset ∨ w.offset + w.width ≤ a := by
      have : ¬ (w.offset ≤ a ∧ a < w.offset + w.width) := fun p => h ⟨w,hw,p⟩
      omega
    exact (writes_frame xs s a (fun x hx => away x ((same x).mp hx))).trans
      (writes_frame ws s a away).symm

private theorem members (x86 : Bool) (a b c d e f g h i j w : Write) :
    w ∈ ([a,b,d,e] ++ (if x86 then [g,f,h,i] else [f,h,i,g]) ++ [c] ++ [j]) ↔
      w ∈ [a,b,c,d,e,f,g,h,i,j] := by
  cases x86 <;> simp [or_left_comm, or_comm]

theorem published (x86 : Bool) (b : StreamFree.Bounds l.base p.extent) (m r : Bytes) (i : Nat) :
    (Write.mk l.base.root 8 i).apply (staged x86 l m r i) = install l m r i := by
  have order : applyWrites (body x86 l m r i ++ [⟨l.base.root,8,i⟩]) (reserve l m i) =
      applyWrites (fields l m (decode r) i) (reserve l m i) := by
    apply reordered (separation b i m r)
    intro w
    exact members x86 _ _ _ _ _ _ _ _ _ _ w
  simp only [applyWrites,List.foldl_append,List.foldl_cons,List.foldl_nil] at order
  exact order

end Quic.StreamNew.Registered
