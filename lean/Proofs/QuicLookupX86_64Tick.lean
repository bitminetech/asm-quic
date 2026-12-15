import Proofs.QuicLookupX86_64Admit

namespace Quic.Lookup.X86_64
open X86
open Quic.Slot (TableKind)
open Quic.Baseline (Region Address)
open Quic.StreamDropRx.X86_64 (MemoryFrame)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
variable {os : OS} {k : TableKind} {c : Call os k} {s t u : Cpu}


open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
theorem Route.cons {head : Obs} {tail} (step : Route c s [head] t) (after : Route c t tail u) :
    Route c s (head::tail) u := .append step after

abbrev Index (k : TableKind) := Fin (encodings k).length
def inst (k : TableKind) (i : Index k) := (encodings k)[i.val].2.2
def off (k : TableKind) (i : Index k) := (encodings k)[i.val].1
def chunk (k : TableKind) (i : Index k) :=
  (List.range (inst k i).len).map (fun j => (body k)[off k i+j]!)

theorem offsetFits (k : TableKind) : ∀ i : Index k, off k i < 48 := by cases k <;> decide +kernel
theorem tableBound (k : TableKind) : ∀ i : Index k, off k i + (inst k i).len ≤ (body k).length := by
  cases k <;> decide +kernel

theorem lookup (k : TableKind) : ∀ i : Index k,
    (encodings k).find? (fun row => row.1 == off k i) = some (off k i,chunk k i,inst k i) := by
  cases k <;> decide +kernel

theorem fetchImage (f : Kept c s) (i : Index k) (pc : s.rip = addr c.d.b.entry (off k i)) :
    fetchBody k c.d.b.entry s = some (inst k i) := by
  have ptr : s.rip - c.d.b.entry = BitVec.ofNat 64 (off k i) := by rw [pc];unfold addr;bv_omega
  unfold fetchBody
  rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := offsetFits k i;omega),lookup]
  have img := Kept.text f
  rw [show Linked.image os.profile k = body k by cases os <;> cases k <;> rfl] at img
  have same : liveBytes s.mem s.rip (inst k i).len = chunk k i := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound k i
    have jBound := List.mem_range.mp hj
    have sum : addr (addr c.d.b.entry (off k i)) j = atByte c.d.b.entry (off k i+j) := by
      simp [addr,atByte,BitVec.ofNat_add,BitVec.add_assoc]
    rw [pc,sum,img _ (by omega),getElem!_pos _ _ (by omega)]
  simp only [same,beq_self_eq_true,if_true]

theorem tick {i : Nat} {op : Instr} {e : Obs} (hi : i < (encodings k).length)
    (pc : s.rip = addr c.d.b.entry (off k ⟨i,hi⟩)) (live : s.ms = none)
    (f : Kept c s) (decoded : inst k ⟨i,hi⟩ = op) (obs : observe s op = e)
    (exec : step op s = t)
    (rd : ∀ a w, e.2.1 = some (a,w) → inside (c.d.b.stack os.profile) a w)
    (wr : ∀ a w, e.2.2 = some (a,w) → inside (c.d.b.frame os.profile) a w) :
    Route c s [e] t := by
  subst t e op
  refine .one ?_ live (fetchImage f _ pc) rd wr
  rw [pc]
  exact member (r := c.d.b.code os.profile k) (i := off k ⟨i,hi⟩)
    (c.d.valid.code _ (by simp)).1 (by rw [codeWidth];exact offsetFits _ _)

theorem quiet {i : Nat} {op : Instr} (hi : i < (encodings k).length)
    (pc : s.rip = addr c.d.b.entry (off k ⟨i,hi⟩)) (live : s.ms = none)
    (f : Kept c s) (decoded : inst k ⟨i,hi⟩ = op)
    (idle : observe s op = (s.rip,none,none)) (exec : step op s = t) :
    Route c s [(addr c.d.b.entry (off k ⟨i,hi⟩),none,none)] t :=
  tick hi pc live f decoded (idle.trans (by rw [pc])) exec
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

end Quic.Lookup.X86_64
