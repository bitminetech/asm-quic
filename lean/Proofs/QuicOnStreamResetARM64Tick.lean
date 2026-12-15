import Proofs.QuicOnStreamResetARM64First
import Proofs.QuicOnStreamResetBounds

namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)

abbrev Kept (c : Call os) (s : State) := MemoryFrame c.d.writable c.s.mem s.mem
abbrev Private (c : Call os) (s : State) := MemoryFrame c.d.frame.Contains c.s.mem s.mem

theorem Private.kept (f : Private c s) : Kept c s :=
  f.weaken (fun _ hi => .inl hi)

theorem Kept.loaded (f : Kept c s) : Loaded c.d s.mem.read8 :=
  c.loans.loaded c.loaded f.outside

theorem Private.agree (f : Private c s) :
    Lookup.Public c.d.d (c.d.adjusted (header s.mem c.d.d.b.state)) := by
  have eq (yes : c.d.d.v.valid) :
      c.d.d.v.header c.d.d.v.offset = header s.mem c.d.d.b.state c.d.d.v.offset := by
    have a : s.mem.read32 (c.d.d.b.state+c.d.d.v.offset) =
        c.s.mem.read32 (c.d.d.b.state+c.d.d.v.offset) := by
      apply f.read32
      simpa [atByte] using c.loans.selected yes (j := 0) (by decide)
    have b : s.mem.read32 (c.d.d.b.state+c.d.d.v.offset+4) =
        c.s.mem.read32 (c.d.d.b.state+c.d.d.v.offset+4) :=
      f.read32 _ (c.loans.selected yes (j := 4) (by decide))
    rw [c.headers]
    unfold header
    rw [a,b]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun yes => congrArg Slot.Header.generation (eq yes),
    fun yes _ => congrArg Slot.Header.inUse (eq yes)⟩

theorem codeWidth (c : Call os) : c.d.code.size = 72 := by cases os <;> rfl

theorem callerImage (f : Kept c s) : HasImage c.d.entry s.mem := by
  intro i
  obtain ⟨align,exec,got⟩ := c.code i
  refine ⟨align,(f.executable _ _).trans exec,?_⟩
  rw [← got,f.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 18 := i.isLt
  have size : (c.d.code).size = 72 := by cases os <;> rfl
  have mem : c.d.code ∈ c.d.texts := by simp [Data.texts]
  exact c.loans.noText mem (member (c.loans.text _ mem).1 (i := 4*i.val+j) (by omega))

theorem lookupImage (f : Kept c s) : Lookup.ARM64.HasImage .stream c.d.d.b.entry s.mem := by
  intro i
  obtain ⟨align,exec,got⟩ := c.lookupImage i
  refine ⟨align,(f.executable _ _).trans exec,?_⟩
  rw [← got,f.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 13 := i.isLt
  have size : (c.d.d.b.code os.profile .stream).size = 52 := by cases os <;> rfl
  have mem : c.d.d.b.code os.profile .stream ∈ c.d.texts := by simp [Data.texts]
  exact c.loans.noText mem (member (c.loans.text _ mem).1 (i := 4*i.val+j) (by omega))

theorem slotImage (f : Kept c s) : Slot.ARM64.HasImage c.d.d.b.target s.mem := by
  intro i
  obtain ⟨align,exec,got⟩ := c.child i
  refine ⟨align,(f.executable _ _).trans exec,?_⟩
  rw [← got,f.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 19 := i.isLt
  have size : (c.d.d.b.callee os.profile).size = 76 := by cases os <;> rfl
  have mem : c.d.d.b.callee os.profile ∈ c.d.texts := by simp [Data.texts]
  exact c.loans.noText mem (member (c.loans.text _ mem).1 (i := 4*i.val+j) (by omega))

theorem tick {i : Nat} {op : Instr} {e : Obs} (hi : i < words.length)
    (pc : s.pc = address c.d.entry i) (live : s.status = .Running)
    (f : Kept c s) (decoded : instruction i = op) (obs : observe s op = e)
    (step : (program c.d.entry).evalInst op s = t)
    (rd : ∀ a w, e.2.1 = some (a,w) → access c.d c.d.stack a w)
    (wr : ∀ a w, e.2.2 = some (a,w) → access c.d c.d.frame a w) :
    Route c s [e] t := by
  subst e t op
  refine .one ?_ live ?_ rd wr
  · rw [pc]
    have width : words.length = 18 := rfl
    exact member (r := c.d.code) (i := 4*i) (c.loans.text c.d.code (by simp [Data.texts])).1
      (by rw [codeWidth];omega)
  · rw [pc]
    exact fetchAt (callerImage f) ⟨i,hi⟩

theorem quiet {i : Nat} {op : Instr} (hi : i < words.length)
    (pc : s.pc = address c.d.entry i) (live : s.status = .Running)
    (f : Kept c s) (decoded : instruction i = op)
    (idle : observe s op = (s.pc,none,none))
    (step : (program c.d.entry).evalInst op s = t) :
    Route c s [(address c.d.entry i,none,none)] t :=
  tick hi pc live f decoded (idle.trans (by rw [pc])) step
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

end Quic.OnStreamReset.ARM64
