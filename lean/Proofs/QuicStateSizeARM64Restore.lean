import Proofs.QuicStateSizeARM64Entry

namespace Quic.StateSize.ARM64

open Arm64 hiding TraceEvent
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Load Profile Event)
open Quic.Layout.ARM64 (OS configPtr extentPtr outputPtr byteAt)
open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_readOutside write64_canRead)
open Quic.ShellInit.ARM64 (saveBase saved slot saveWords savePre save readPair readLast alignedMask saveAligned atSite)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)

variable {os : OS} {l : Load os.profile} {a : Invocation os}
open Quic.Layout.ARM64 (readWord_at)

open Quic.ShellInit.ARM64 (restorePair)

def permitted (s : State) (v : Address) := (scratch s).Contains v ∨ (resultRegion s).Contains v

structure Saved (s : State) (m : Memory) : Prop where
  safe : MemoryFrame (permitted s) s.mem m
  restore : ∀ i < 12, m.read64 (slot s i) = saved s i

theorem postFetch {os base s m} (e : Start os base s)
    (f : MemoryFrame (permitted s) s.mem m) (i : Fin (words os).length) :
    (program os base).fetchMem m (atSite base i) = decode (words os)[i.val] := by
  obtain ⟨aligned, executable, word⟩ := e.image i
  change (atSite base i).toNat % 4 = 0 at aligned
  change s.mem.canExec (atSite base i) 4 = true at executable
  change s.mem.read32 (atSite base i) = _ at word
  have exec := (f.executable (atSite base i) 4).trans executable
  have word' : m.read32 (atSite base i) = (words os)[i.val] := by
    rw [← word, f.read32]
    intro j hj h
    apply h.elim (fun hs => e.stackApart _ hs) (fun hr => e.resultApart _ hr)
    rw [atSite,BitVec.add_assoc,← BitVec.ofNat_add]
    exact inside e.code (by change 4*i.val+j < 108; have hh : i.val < 27 := i.isLt; omega)
  have noHook : (program os base).externAt? (atSite base i) = none := rfl
  simp [Program.fetchMem, noHook, aligned, exec, word']

theorem retiredPost {os base s t u i event stepIndex}
    (e : Start os base s) (f : MemoryFrame (permitted s) s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base stepIndex)
    (bound : stepIndex < (words os).length)
    (decoded : decode (words os)[stepIndex] = some i)
    (seen : observe t i = event) (eval : (program os base).evalInst i t = u) :
    Fetched (program os base) t [event] u := by
  have fetch : (program os base).fetchMem t.mem t.pc = some i := by
    rw [pc]
    exact (postFetch e f ⟨stepIndex, bound⟩).trans decoded
  rw [← seen]
  have tail : Fetched (program os base) ((program os base).evalInst i t) [] u :=
    eval.symm ▸ .done u
  exact .next run fetch tail

private theorem advance (base : Address) (i : Nat) : atSite base i + 4#64 = atSite base (i+1) := by
  unfold atSite
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]


def endTrace (b : Address) (s : State) : List TraceEvent :=
  let rd (i j : Nat) : TraceEvent := (atSite b i,some (saveBase s + BitVec.ofNat 64 j,16),none)
  [rd 20 80,rd 21 64,rd 22 48,rd 23 32,rd 24 16,rd 25 0,(atSite b 26,none,none)]

private def pop (u : State) (b : Address) (s : State) (i j : Nat) (a d : Reg) :=
  ((u.writeReg64 a (saved s j)).writeReg64 d (saved s (j+1))).setPC (atSite b (i+1))

private theorem pair (p : Program) (s u : State) (b : Address) (i j : Nat) (a d : Reg)
    (aligned : u.spAligned = true) (pc : u.pc = atSite b i)
    (lo : u.mem.canRead (u.sp + BitVec.ofNat 64 (8*j)) 8 = true)
    (hi : u.mem.canRead (u.sp + BitVec.ofNat 64 (8*j) + 8) 8 = true)
    (sp : u.sp = saveBase s) (k : Saved s u.mem) (bound : j+1 < 12) :
    p.evalInst (.ldp .W64 false a d (.Offset .sp (BitVec.ofNat 64 (8*j)))) u =
      pop u b s i j a d := by
  rw [readPair p u _ a d aligned lo hi]
  have upper : u.sp + BitVec.ofNat 64 (8*j) + 8 = slot s (j+1) := by
    rw [sp,slot,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have lower : u.sp + BitVec.ofNat 64 (8*j) = slot s j := by rw [sp]; rfl
  unfold restorePair State.advancePC
  rw [upper,lower,k.restore j (by omega),k.restore (j+1) bound]
  change ((u.writeReg64 a (saved s j)).writeReg64 d (saved s (j+1))).setPC (u.pc+4#64) = _
  rw [pc,advance]
  rfl


def beginRestore (b : Address) (s u : State) :=
  (u.writeReg64 .sp (saveBase s)).setPC (atSite b 20)

theorem restore {os b s u} (e : Start os b s) (k : Saved s u.mem) (live : u.status = .Running)
    (env : Quic.Layout.ARM64.ambient ((u.writeReg64 .sp s.sp)) = Quic.Layout.ARM64.ambient s)
    (reserved : u.regs.read 18 = s.regs.read 18)
    (reserved31 : u.regs.read 31 = s.regs.read 31) :
    ∃ t, Fetched (program os b) (beginRestore b s u) (endTrace b s) t ∧
      t.mem = u.mem ∧ t.readReg64 .x0 = u.readReg64 .x0 ∧ savedFrame s t := by
  let m := u.mem
  have aligned := alignedMask (saveBase s) (saveAligned _ e.stack)
  have permit (i : Nat) (hi : i + 8 ≤ 96) :
      m.canRead (saveBase s + BitVec.ofNat 64 i) 8 = true := by
    rw [save_eq,BitVec.add_assoc,show (48 : Address) = BitVec.ofNat 64 48 from rfl,← BitVec.ofNat_add]
    exact k.safe.readable _ _ (e.stackRead _ _ (by omega))
  let u20 := beginRestore b s u
  let u21 := pop u20 b s 20 10 (.gpr 27) (.gpr 28)
  have p20 : Fetched (program os b) u20
      [(atSite b 20,some (saveBase s + BitVec.ofNat 64 80,16),none)] u21 := by
    refine retiredPost (t := u20) (stepIndex := 20) e k.safe live rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp (BitVec.ofNat 64 (8*10))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u20 b 20 10 _ _ ?_ rfl (permit 80 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 80 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 88 (by decide)
  let u22 := pop u21 b s 21 8 (.gpr 25) (.gpr 26)
  have p21 : Fetched (program os b) u21
      [(atSite b 21,some (saveBase s + BitVec.ofNat 64 64,16),none)] u22 := by
    refine retiredPost (t := u21) (stepIndex := 21) e k.safe live rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp (BitVec.ofNat 64 (8*8))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u21 b 21 8 _ _ ?_ rfl (permit 64 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 64 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 72 (by decide)
  let u23 := pop u22 b s 22 6 (.gpr 23) (.gpr 24)
  have p22 : Fetched (program os b) u22
      [(atSite b 22,some (saveBase s + BitVec.ofNat 64 48,16),none)] u23 := by
    refine retiredPost (t := u22) (stepIndex := 22) e k.safe live rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp (BitVec.ofNat 64 (8*6))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u22 b 22 6 _ _ ?_ rfl (permit 48 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 48 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 56 (by decide)
  let u24 := pop u23 b s 23 4 (.gpr 21) (.gpr 22)
  have p23 : Fetched (program os b) u23
      [(atSite b 23,some (saveBase s + BitVec.ofNat 64 32,16),none)] u24 := by
    refine retiredPost (t := u23) (stepIndex := 23) e k.safe live rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp (BitVec.ofNat 64 (8*4))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u23 b 23 4 _ _ ?_ rfl (permit 32 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 32 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 40 (by decide)
  let u25 := pop u24 b s 24 2 (.gpr 19) (.gpr 20)
  have p24 : Fetched (program os b) u24
      [(atSite b 24,some (saveBase s + BitVec.ofNat 64 16,16),none)] u25 := by
    refine retiredPost (t := u24) (stepIndex := 24) e k.safe live rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp (BitVec.ofNat 64 (8*2))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u24 b 24 2 _ _ ?_ rfl (permit 16 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 16 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 24 (by decide)

  let u26 := pop (u25.writeReg64 .sp s.sp) b s 25 0 (.gpr 29) .lr
  have p25 : Fetched (program os b) u25
      [(atSite b 25,some (saveBase s + BitVec.ofNat 64 0,16),none)] u26 := by
    refine retiredPost (t := u25) (stepIndex := 25) e k.safe live rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96))
      (by cases os <;> decide +kernel) ?_ ?_
    · rw [show saveBase s + BitVec.ofNat 64 0 = saveBase s from BitVec.add_zero _]
      rfl
    · have al : u25.spAligned = true := by
        change (saveBase s &&& 15#64 == 0#64) = true
        rw [aligned]; rfl
      have lo : m.canRead (saveBase s) 8 = true := by simpa using permit 0 (by decide)
      rw [readLast _ _ al lo (permit 8 (by decide))]
      change (((u25.writeReg64 .sp (saveBase s + 96)).writeReg64 (.gpr 29)
        (m.read64 (saveBase s))).writeReg64 .lr (m.read64 (saveBase s + 8))).setPC
        (atSite b 25 + 4#64) = _
      have low : m.read64 (saveBase s) = saved s 0 := by simpa [slot] using k.restore 0 (by decide)
      have high : m.read64 (saveBase s + 8) = saved s 1 := k.restore 1 (by decide)
      rw [advance,low,high,show saveBase s + 96 = s.sp from BitVec.sub_add_cancel _ _]
      rfl
  let t := u26.setPC (s.readReg64 .lr)
  have p26 : Fetched (program os b) u26 [(atSite b 26,none,none)] t := by
    refine retiredPost (t := u26) (stepIndex := 26) e k.safe live rfl (by simp [words])
      (i := .ret .lr) (by cases os <;> decide +kernel) rfl ?_
    change u26.setPC (u26.readReg64 .lr) = _
    rfl
  refine ⟨t,p20.append (p21.append (p22.append (p23.append (p24.append (p25.append p26))))),
    rfl,rfl,rfl,rfl,live,?_,env,funext k.safe.perm⟩

  intro reg h
  have cases' : reg = 18 ∨ reg = 19 ∨ reg = 20 ∨ reg = 21 ∨ reg = 22 ∨ reg = 23 ∨ reg = 24 ∨
      reg = 25 ∨ reg = 26 ∨ reg = 27 ∨ reg = 28 ∨ reg = 29 ∨ reg = 30 ∨ reg = 31 := by bv_omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reserved
  all_goals first | rfl | exact reserved31

end Quic.StateSize.ARM64
