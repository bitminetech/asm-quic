import Proofs.QuicStateSizeARM64Exit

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

open Quic.Layout (Result Outcome status)
open Quic.Layout.ARM64 (ambient)

theorem finish (e : Entry os l a) {u : State}
    (out : Returned (registered os) l a (child l.actualEntry a.cpu) u) :
    ∃ t, Fetched (program os l.actualEntry) u
      (exitTrace l.actualEntry a.cpu (success (cfg a.cpu))) t ∧
      t.mem = finalMem a.cpu ∧ t.readReg64 .x0 = u.readReg64 .x0 ∧ savedFrame a.cpu t := by
  let b := l.actualEntry
  let s := a.cpu
  have pc : u.pc = atSite b 16 := by
    refine out.abi.1.trans ?_
    change a.child.actualCall + 4 = _
    rw [(locations e).2,BitVec.add_assoc]; rfl
  have sp : u.sp = work s := out.abi.2.1
  have live : u.status = .Running := out.abi.2.2.1
  have env : ambient (u.writeReg64 .sp s.sp) = ambient s :=
    congrArg (fun x : State => x.writeReg64 .sp s.sp) out.abi.2.2.2.1
  have regs := out.abi.2.2.2.2
  have r18 : u.regs.read 18 = s.regs.read 18 := regs 18 (by decide)
  have r31 : u.regs.read 31 = s.regs.read 31 := regs 31 (by decide)
  have r19 : u.readReg64 (.gpr 19) = extentPtr s := regs 19 (by decide)
  have result : u.readReg64 .x0 = BitVec.ofNat 64 (status (reference (cfg s))) :=
    Option.some.inj out.status
  have mem : u.mem = laidOut s (reference (cfg s)) := returnedMem e out
  have k : Storage s u.mem 12 := by rw [mem]; exact preserved e.start _
  have saved : Saved s u.mem := ⟨k.safe.weaken (fun _ h => Or.inl h),k.restore⟩
  have choose : Fetched (program os b) u [(atSite b 16,none,none)]
      (if u.readReg64 .x0 ≠ 0 then u.setPC (atSite b 19) else u.setPC (atSite b 17)) := by
    refine retiredPost (t := u) (stepIndex := 16) e.start saved.safe live pc (by simp [words])
      (i := .cbz .W64 true .x0 12)
      (by cases os <;> decide +kernel) (by change (u.pc,none,none) = _; rw [pc]) ?_
    rw [branch]
    unfold State.advancePC
    simp only [pc,atSite,BitVec.add_assoc]
    rfl
  rcases outcomes (cfg s) with bad|⟨r,good,_⟩
  · have nz : u.readReg64 .x0 ≠ 0 := by rw [result,bad]; decide
    rw [if_pos nz] at choose
    obtain ⟨t,run,m,abi⟩ := epilogue (u := u.setPC (atSite b 19)) e.start saved
      ⟨sp,live,env,r18,r31⟩ rfl
    refine ⟨t,?_,?_,abi⟩
    · change Fetched (program os b) u (exitTrace b s (success (cfg s))) t
      rw [success,output,bad]
      exact choose.append run
    · change t.mem = finalMem s
      rw [finalMem,output,bad]
      rw [bad] at mem
      exact m.trans mem
  · have ok : u.readReg64 .x0 = 0 := by rw [result,good]; rfl
    rw [if_neg (by exact fun h => h ok)] at choose
    rw [good] at mem
    let x := u.setPC (atSite b 17)
    let w := BitVec.ofNat 64 r.stateSize
    let y := (x.writeReg64 (.gpr 9) w).setPC (atSite b 18)
    let z := (y.setMem (u.mem.write64 (extentPtr s) w)).setPC (atSite b 19)
    have rd : Fetched (program os b) x [(atSite b 17,some (work s+16,8),none)] y := by
      refine retiredPost (t := x) (stepIndex := 17) e.start saved.safe live rfl (by simp [words])
        (i := .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 16))
        (by cases os <;> decide +kernel) ?_ ?_
      · change (atSite b 17,some (u.sp+16,8),none) = _
        rw [sp]
      · have align : x.spAligned = true := by
          change (u.sp &&& 15#64 == 0#64) = true
          rw [sp,alignedMask _ (workAligned e)]; rfl
        have can : x.mem.canRead (x.sp+16) 8 = true := by
          change u.mem.canRead (u.sp+16) 8 = true
          rw [sp]; exact k.safe.readable _ _ (e.readStack 16 8 (by decide))
        rw [loaded _ _ align can]
        change (x.writeReg64 (.gpr 9) (u.mem.read64 (u.sp+16))).setPC (atSite b 17+4) = _
        rw [sp,mem,firstWord,atSite,BitVec.add_assoc]
        rfl
    have wr : Fetched (program os b) y [(atSite b 18,none,some (extentPtr s,8))] z := by
      have dest : y.readReg64 (.gpr 19) + 0 = extentPtr s := by
        change u.readReg64 (.gpr 19) + 0 = _
        rw [r19]; simp
      refine retiredPost (t := y) (stepIndex := 18) e.start saved.safe live rfl (by simp [words])
        (i := .str .X64 (.gpr 9) (.Offset (.gpr 19) 0))
        (by cases os <;> decide +kernel) ?_ ?_
      · change (atSite b 18,none,some (y.readReg64 (.gpr 19) + 0,8)) = _
        rw [dest]
      · rw [store64 _ _ _ _ _ (by rw [dest]; exact (k.safe.writeable _ _).trans e.writeResult),dest]
        change (y.setMem (u.mem.write64 (extentPtr s) w)).setPC (atSite b 18+4) = _
        rw [atSite,BitVec.add_assoc]; rfl
    obtain ⟨t,run,m,abi⟩ := epilogue (u := z) e.start (savedAfter e k w) ⟨sp,live,env,r18,r31⟩ rfl
    refine ⟨t,?_,?_,abi⟩
    · change Fetched (program os b) u (exitTrace b s (success (cfg s))) t
      rw [success,output,good]
      exact choose.append (rd.append (wr.append run))
    · change t.mem = finalMem s
      rw [finalMem,output,good]
      refine m.trans ?_
      change u.mem.write64 (extentPtr s) w = _
      rw [mem]

end Quic.StateSize.ARM64
