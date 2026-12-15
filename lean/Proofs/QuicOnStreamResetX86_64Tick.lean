import Proofs.QuicOnStreamResetX86_64First
import Proofs.QuicOnStreamResetBounds

namespace Quic.OnStreamReset.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)

abbrev Kept (c : Call os) (s : Cpu) := MemoryFrame c.d.writable c.s.mem s.mem
abbrev Private (c : Call os) (s : Cpu) := MemoryFrame c.d.frame.Contains c.s.mem s.mem

theorem Private.kept (f : Private c s) : Kept c s :=
  f.weaken (fun _ hi => .inl hi)

theorem Kept.loaded (f : Kept c s) : Loaded c.d s.mem.read :=
  c.loans.loaded c.loaded f

theorem Private.agree (f : Private c s) :
    Lookup.Public c.d.d (c.d.adjusted (header s.mem c.d.d.b.state)) := by
  have eq (yes : c.d.d.v.valid) :
      c.d.d.v.header c.d.d.v.offset = header s.mem c.d.d.b.state c.d.d.v.offset := by
    have a : s.mem.readSize .d (c.d.d.b.state+c.d.d.v.offset) =
        c.s.mem.readSize .d (c.d.d.b.state+c.d.d.v.offset) := by
      apply f.readN
      simpa [atByte] using c.loans.selected yes (j := 0) (by decide)
    have b : s.mem.readSize .d (c.d.d.b.state+c.d.d.v.offset+4) =
        c.s.mem.readSize .d (c.d.d.b.state+c.d.d.v.offset+4) :=
      f.readN _ 4 (c.loans.selected yes (j := 4) (by decide))
    rw [c.headers]
    unfold header
    rw [a,b]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun yes => congrArg Slot.Header.generation (eq yes),
    fun yes _ => congrArg Slot.Header.inUse (eq yes)⟩

abbrev Index := Fin encodings.length
def inst (i : Index) := encodings[i.val].2.2
def off (i : Index) := encodings[i.val].1
def chunk (i : Index) :=
  (List.range (inst i).len).map (fun j => body[off i+j]!)

theorem offsetFits : ∀ i : Index, off i < 63 := by decide +kernel
theorem tableBound : ∀ i : Index, off i + (inst i).len ≤ body.length := by
  decide +kernel

theorem findEncoding : ∀ i : Index,
    encodings.find? (fun row => row.1 == off i) = some (off i,chunk i,inst i) := by
  decide +kernel

theorem fetchImage (f : Kept c s) (i : Index) (pc : s.rip = addr c.d.entry (off i)) :
    fetchBody c.d.entry s = some (inst i) := by
  have ptr : s.rip - c.d.entry = BitVec.ofNat 64 (off i) := by rw [pc];unfold addr;bv_omega
  unfold fetchBody
  rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := offsetFits i;omega),findEncoding]
  have img := (Kept.loaded f).code
  rw [show Linked.text os.profile = body by cases os <;> rfl] at img
  have same : liveBytes s.mem s.rip (inst i).len = chunk i := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    have sum : addr (addr c.d.entry (off i)) j = atByte c.d.entry (off i+j) := by
      simp [addr,atByte,BitVec.ofNat_add,BitVec.add_assoc]
    rw [pc,sum,img _ (by omega),getElem!_pos _ _ (by omega)]
  simp only [same,beq_self_eq_true,if_true]

theorem tick {i : Nat} {op : Instr} {e : Obs} (hi : i < encodings.length)
    (pc : s.rip = addr c.d.entry (off ⟨i,hi⟩)) (live : s.ms = none)
    (f : Kept c s) (decoded : inst ⟨i,hi⟩ = op) (obs : observe s op = e)
    (exec : step op s = t)
    (rd : ∀ a w, e.2.1 = some (a,w) → access c.d c.d.stack a w)
    (wr : ∀ a w, e.2.2 = some (a,w) → access c.d c.d.frame a w) :
    Route c s [e] t := by
  subst t e op
  refine .one ?_ live (fetchImage f _ pc) rd wr
  rw [pc]
  exact member (r := c.d.code) (i := off ⟨i,hi⟩)
    (c.loans.text c.d.code (by simp [Data.texts])).1 (by rw [width];exact offsetFits _)

theorem quiet {i : Nat} {op : Instr} (hi : i < encodings.length)
    (pc : s.rip = addr c.d.entry (off ⟨i,hi⟩)) (live : s.ms = none)
    (f : Kept c s) (decoded : inst ⟨i,hi⟩ = op)
    (idle : observe s op = (s.rip,none,none)) (exec : step op s = t) :
    Route c s [(addr c.d.entry (off ⟨i,hi⟩),none,none)] t :=
  tick hi pc live f decoded (idle.trans (by rw [pc])) exec
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

end Quic.OnStreamReset.X86_64
