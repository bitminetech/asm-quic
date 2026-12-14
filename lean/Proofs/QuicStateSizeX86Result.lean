import Proofs.QuicStateSizeX86Entry

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.Layout (Outcome Result status)
open Quic.Layout.X86_64 (publishMemory)
open Quic.CloseTimer.X86_64 (read_write_word)
def cfg (s : Cpu) := byteAt s s.regs.rdi
def temporary (s : Cpu) : Region := ⟨addr (work s) 56,32⟩

def laidOut (b : Address) (s : Cpu) (o : Outcome) :=
  match o with
  | .layout r => publishMemory (child b s).mem (addr (work s) 56) r
  | _ => (child b s).mem

theorem returnedMem (e : Entry os l a) {t : Cpu}
    (out : Returned (registered os) l a (child l.actualEntry a.cpu) t) :
    t.mem = laidOut l.actualEntry a.cpu (reference (cfg a.cpu)) := by
  let x := child l.actualEntry a.cpu
  have h := ready e
  obtain ⟨ad⟩ : Nonempty (Quic.Layout.X86_64.Entry os a.child x) := h.admitted
  obtain ⟨tr,done,run⟩ := Quic.Layout.X86_64.executionEffects ad
  obtain ⟨other,exec⟩ := out.execution
  obtain ⟨_,same⟩ := Quic.Layout.X86_64.fetched_deterministic run.executed (t := done) (u := t) exec
  have ref : (Quic.Layout.X86_64.registered os).reference a.child x = reference (cfg a.cpu) := h.agrees
  have mem := run.memory
  rw [same,ref] at mem
  cases h : reference (cfg a.cpu) <;> rw [h] at mem <;> exact mem

theorem localFrame (e : Entry os l a) (o : Outcome) :
    MemoryFrame (temporary a.cpu).Contains (child l.actualEntry a.cpu).mem (laidOut l.actualEntry a.cpu o) := by
  have ok : (temporary a.cpu).Valid := (stackPart e (d := 56) (n := 32) (by decide)).1
  have hit (d : Nat) (h : d+8 ≤ 32) (i : Nat) (hi : i < 8) :
      (temporary a.cpu).Contains (addr (work a.cpu) 56 + BitVec.ofNat 64 d + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact inside ok (by change d+i < 32; omega)
  cases o with
  | invalid | small => exact .refl _ _
  | layout r =>
    unfold laidOut publishMemory
    exact (((MemoryFrame.word _ _ _ (by simpa using hit 0 (by decide))).trans
      (.word _ _ _ (hit 8 (by decide)))).trans (.word _ _ _ (hit 16 (by decide)))).trans
      (.word _ _ _ (hit 24 (by decide)))

theorem localLimit (e : Entry os l a) {v} (h : (temporary a.cpu).Contains v) :
    (work a.cpu).toNat ≤ v.toNat ∧ v.toNat < (work a.cpu).toNat + 88 := by
  have n : (addr (work a.cpu) 56).toNat = (work a.cpu).toNat + 56 :=
    offset_nat (stackValid e) (d := 56) (w := 32) (by change 56+32 ≤ 152; decide) (by decide)
  change (addr (work a.cpu) 56).toNat ≤ v.toNat ∧ v.toNat < (addr (work a.cpu) 56).toNat + 32 at h
  omega

theorem safeAfter (e : Entry os l a) (o : Outcome) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (laidOut l.actualEntry a.cpu o) := by
  refine (preSafe13 e).trans ((localFrame e o).weaken ?_)
  intro v h
  have n := localLimit e h
  exact ⟨n.1,Nat.lt_of_lt_of_le n.2 (Nat.add_le_add_left (by decide : 88 ≤ 144) _)⟩

theorem firstWord (m : Mem) (p : Address) (r : Result) :
    (publishMemory m p r).readSize .q p = BitVec.ofNat 64 r.stateSize := by
  have skip (t : Mem) (i : Nat) (w : Val) (lo : 8 ≤ i) (hi : i ≤ 24) :
      (t.writeSize .q (addr p i) w).readSize .q p = t.readSize .q p := by
    have h := separate t p i 0 w (by omega) (by decide) (by omega)
    simpa [addr] using h
  let a := m.writeSize .q p (BitVec.ofNat 64 r.stateSize)
  let b := a.writeSize .q (addr p 8) (BitVec.ofNat 64 r.connectionOffset)
  let c := b.writeSize .q (addr p 16) (BitVec.ofNat 64 r.streamOffset)
  refine (skip c 24 (BitVec.ofNat 64 r.heapOffset) (by decide) (by decide)).trans ?_
  refine (skip b 16 (BitVec.ofNat 64 r.streamOffset) (by decide) (by decide)).trans ?_
  refine (skip a 8 (BitVec.ofNat 64 r.connectionOffset) (by decide) (by decide)).trans ?_
  exact read_write_word _ _ _

def finalMem (b : Address) (s : Cpu) :=
  let m := laidOut b s (reference (cfg s))
  match output (cfg s) with
  | some n => m.writeSize .q s.regs.rsi (BitVec.ofNat 64 n)
  | none => m

theorem finalStore (e : Entry os l a) :
    MemoryFrame (outputRegion a.cpu).Contains (laidOut l.actualEntry a.cpu (reference (cfg a.cpu)))
      (finalMem l.actualEntry a.cpu) := by
  unfold finalMem
  cases output (cfg a.cpu) with
  | none => exact .refl _ _
  | some n => exact .word _ _ _ (fun _ hi => inside e.geometry.outputValid hi)

theorem finalSafe (e : Entry os l a) :
    MemoryFrame (allowed a.cpu) a.cpu.mem (finalMem l.actualEntry a.cpu) :=
  ((safeAfter e _).weaken (fun _ h => Or.inl h)).trans ((finalStore e).weaken (fun _ h => Or.inr h))

theorem popRead (e : Entry os l a) (d : Nat) (lo : 96 ≤ d) (hi : d ≤ 136) :
    (finalMem l.actualEntry a.cpu).readSize .q (addr (work a.cpu) d) =
    (child l.actualEntry a.cpu).mem.readSize .q (addr (work a.cpu) d) := by
  refine ((finalStore e).read64 _ ?_).trans ((localFrame e _).read64 _ ?_)
  · intro i h
    exact frameApart e (r := (buffers l a).output) (by simp) _
      (scratchIn (stackOffset e (d := d) (i := i) (by omega)))
  · intro i h bad
    have bound := (localLimit e bad).2
    rw [addr,BitVec.add_assoc,← BitVec.ofNat_add] at bound
    have n : (work a.cpu + BitVec.ofNat 64 (d+i)).toNat = (work a.cpu).toNat + (d+i) :=
      offset_nat (stackValid e) (d := d+i) (w := 1) (by change d+i+1 ≤ 152; omega) (by decide)
    omega

theorem returnRead (e : Entry os l a) :
    (finalMem l.actualEntry a.cpu).readSize .q a.cpu.regs.rsp = resume l := by
  refine ((finalSafe e).read64 _ ?_).trans e.ret
  intro i hi h
  have eq : a.cpu.regs.rsp + BitVec.ofNat 64 i = work a.cpu + BitVec.ofNat 64 (144+i) := by
    rw [BitVec.ofNat_add]; unfold work; bv_omega
  rw [eq] at h
  rcases h with h|h
  · have n : (work a.cpu + BitVec.ofNat 64 (144+i)).toNat = (work a.cpu).toNat + (144+i) :=
      offset_nat (stackValid e) (d := 144+i) (w := 1) (by change 144+i+1 ≤ 152; omega) (by decide)
    have lt : (work a.cpu + BitVec.ofNat 64 (144+i)).toNat < (work a.cpu).toNat + 144 := h.2
    omega
  · exact frameApart e (r := (buffers l a).output) (by simp) _
      (inside (stackValid e) (by change 144+i < 152; omega)) h

end Quic.StateSize.X86_64
