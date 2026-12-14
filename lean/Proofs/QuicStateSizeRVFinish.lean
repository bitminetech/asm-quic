import Proofs.QuicStateSizeRVWrite
import Proofs.QuicStateSizeRVDecode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.StateSize.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)
open Quic.Put24.Contract (Load)
open Quic.ShellInit.RISCV64 (executeSite Holds ReadGrant)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000





variable {c : Context} {n : Load .linuxRV} {s : RAMMachine}


open Quic.Layout (Result status)
open Quic.StateSize.Registered (Returned success outcomes)

def exitTrace (c : Context) (ok : Bool) :=
  (atSite c.base 56,none,none) :: ((if ok then writeTrace c else []) ++ postTrace c)

theorem finish (e : Entry c n) (h : AtLayout c n s) {t : Quic.Layout.RISCV64.State}
    (out : Returned registered n c (embedded c s) t) :
    ∃ u, Fetched c.base t.machine (exitTrace c (success (cfg c))) u ∧
      StateOK c n u 13 true ∧ u.regs.get? .x10 = t.machine.regs.get? .x10 ∧ NormalReturn c u := by
  obtain ⟨f,dest,holds⟩ := fromLayout e h out
  let v := BitVec.ofNat 64 (status (reference (cfg c)))
  have result : t.machine.regs.get? .x10 = some v := out.status
  let a := stage c t.machine 56 2
  have fa := f.toStateOK.nextPC 56 2
  have pc : a.regs.get? .PC = some (atSite c.base 56) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have ra : a.regs.get? .x10 = some v :=
    (read_put_other _ .nextPC .x10 _ (by decide)).trans result
  have dec : DecodedAt c t.machine 56 2 (.C_BNEZ (4,cr 2)) :=
    .compressed _ (by decide) (decode56 _ (zca e f.stable))
  have obs : observeAt c.base t.machine = some (atSite c.base 56,none,none) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt c.base 56 (by decide)]
    rfl
  have jump : atSite c.base 56 + 8 = atSite c.base 64 := by rw [atSite,BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (atSite c.base 56 + sign_extend (m := 64) (8#13)) 0 = 0#1 := by
    change Sail.BitVec.access (atSite c.base 56 + 8) 0 = 0#1
    rw [jump]; exact e.alignedCode 64 (by decide)
  have branch := branchNE a _ v pc ra aligned (zca e fa.stable)
  rw [jump] at branch
  rcases outcomes (cfg c) with bad|⟨r,good,_⟩
  · have no : v ≠ 0 := by unfold v; rw [bad]; decide
    rw [if_neg no] at branch
    let b := put a .nextPC (atSite c.base 64)
    let d := put b .PC (atSite c.base 64)
    have fb : StateOK c n b 13 false := fa.putReg _ _ (by decide)
    have noOutput : output (cfg c) = none := by rw [output,bad]
    have fd : Ready c n d 13 64 true := by
      refine ⟨⟨(fb.putReg .PC _ (by decide)).stable,fb.saved,?_,?_⟩,read_put _ _ _,?_⟩
      · exact fun p away _ => fb.frame p away (fun bad => by cases bad)
      · intro _ _ value; rw [noOutput] at value; cases value
      · simp (disch := decide) only [d,b,a,stage,read_put_other,f.sp]
    obtain ⟨u,run,ok,st,abi⟩ := epilogue e fd
    refine ⟨u,?_,ok,st.trans ?_,abi⟩
    · rw [exitTrace,success,noOutput]
      exact .next obs (retireAt e f.stable f.pc (by decide) dec branch (read_put _ _ _)) run
    · simp (disch := decide) only [d,b,a,stage,read_put_other]
  · have yes : v = 0 := by unfold v; rw [good]; rfl
    rw [if_pos yes] at branch
    let b := put a .PC (atSite c.base 58)
    have fb : Ready c n b 13 58 false := by
      refine ⟨fa.putReg .PC _ (by decide),read_put _ _ _,?_⟩
      simp (disch := decide) only [b,a,stage,read_put_other,f.sp]
    have ptr : b.regs.get? .x9 = some c.dest := by
      simp (disch := decide) only [b,a,stage,read_put_other,dest]
    obtain ⟨d,write,fd,x⟩ := writeSize e fb ptr r good (holds r good)
    obtain ⟨u,run,ok,st,abi⟩ := epilogue e fd
    refine ⟨u,?_,ok,st.trans (x.trans ?_),abi⟩
    · rw [exitTrace,success,output,good]
      exact .next obs (retireAt e f.stable f.pc (by decide) dec branch (read_put _ _ _)) (write.append run)
    · simp (disch := decide) only [b,a,stage,read_put_other]

end Quic.StateSize.RISCV64
