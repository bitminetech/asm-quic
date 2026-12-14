import Proofs.QuicStateSizeRVResult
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
open Quic.StateSize.Registered (success)

theorem StateOK.commit (e : Entry c n) (f : StateOK c n s 13 false)
    (r : Result) (ok : reference (cfg c) = .layout r) :
    StateOK c n (patchWord s c.physicalCount (BitVec.ofNat 64 r.stateSize)) 13 true := by
  refine ⟨f.stable.patch _ _ e.countSafe,?_,?_,?_⟩
  · intro i hi
    apply disjointPatch (f.saved i hi)
    exact fun p stack count => e.separated p count (stackSlot c i hi p stack)
  · intro p away out
    have yes : success (cfg c) = true := by rw [success,output,ok]; rfl
    rw [patchWord_outside _ _ _ _ (fun j hj eq => out rfl yes ⟨j,hj,BitVec.eq_of_toNat_eq eq⟩)]
    exact f.frame p away (fun bad => by cases bad)
  · intro _ v hv
    simp only [output,ok,Option.some.injEq] at hv
    subst v
    exact patchWord_byte _ _ _

def writeTrace (c : Context) : List TraceEvent :=
  [(atSite c.base 58,some (stackBase c+128,8),none),(atSite c.base 60,none,some (c.dest,8))]

theorem writeSize (e : Entry c n) (f : Ready c n s 13 58 false)
    (dest : s.regs.get? .x9 = some c.dest)
    (r : Result) (ok : reference (cfg c) = .layout r)
    (held : Holds s (c.physicalStack+128) (BitVec.ofNat 64 r.stateSize)) :
    ∃ t, Fetched c.base s (writeTrace c) t ∧ Ready c n t 13 64 true ∧
      t.regs.get? .x10 = s.regs.get? .x10 := by
  let w := BitVec.ofNat 64 r.stateSize
  let u := stage c s 58 2
  have fu := f.toStateOK.nextPC 58 2
  have sp : u.regs.get? .x2 = some (stackBase c) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have d58 : DecodedAt c s 58 2 (.C_LDSP (16,.Regidx 5)) :=
    .compressed _ (by decide) (decode58 _ (zca e f.stable))
  have effect : (executeSite (.C_LDSP (16,.Regidx 5))).run u =
      .ok (.Retire_Success ()) (put u .x5 w) := by
    change (execute_LOAD 128 (.Regidx 2) (.Regidx 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u w)
    exact grantRead e fu.stable _ (read2 _ _ sp)
      (e.restore u fu.stable 128 (by decide) (by decide) w held)
      (alignedOffset _ 128 e.alignedStack (by decide))
  have obs : observeAt c.base s = some (atSite c.base 58,some (stackBase c+128,8),none) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt _ 58 (by decide),f.sp]
    rfl
  let a := regStep c s 58 2 .x5 w
  obtain ⟨r58,fa⟩ := regTrace (reg := .x5) (value := w) e f (by decide)
    d58 (by decide) (by decide) (by decide) effect obs
  have pc : a.regs.get? .PC = some (atSite c.base 60) := fa.pc
  have addr : a.regs.get? .x9 = some c.dest := by
    simp (disch := decide) only [a,regStep,stage,read_put_other,dest]
  have obs' : observeAt c.base a = some (atSite c.base 60,none,some (c.dest,8)) := by
    simp only [observeAt,pc,Bind.bind,Option.bind,offsetAt _ 60 (by decide),addr]; rfl
  let b := stage c a 60 4
  let d := patchWord b c.physicalCount w
  have fb := fa.toStateOK.nextPC 60 4
  have fd : StateOK c n d 13 true := StateOK.commit e fb r ok
  have ptr : b.regs.get? .x9 = some c.dest :=
    (read_put_other _ .nextPC .x9 _ (by decide)).trans addr
  have val : b.regs.get? .x5 = some w := by
    simp (disch := decide) only [b,a,stage,regStep,read_put_other,read_put]
  have d60 : DecodedAt c a 60 4 (.STORE (0,.Regidx 5,.Regidx 9,8)) := by
    refine .full _ (by decide) ?_
    rw [wordAt _ _ _ (by decide)]
    exact decode60 a (noLanding e fa.stable)
  have eff : (executeSite (.STORE (0,.Regidx 5,.Regidx 9,8))).run b = .ok (.Retire_Success ()) d :=
    run_store_word _ _ (e.writeCount b fb.stable) e.geometry.align.2.1 _ (read9 _ _ ptr)
      (by change c.dest+0#64 = c.dest; simp) (read5 _ _ val)
  have npc : d.regs.get? .nextPC = some (atSite c.base 64) := by
    unfold d; rw [wordRegs]; exact read_put _ _ _
  refine ⟨_,r58.append (.next obs' (retireAt e fa.stable pc (by decide) d60 eff npc) (.done _)),
    ⟨fd.putReg .PC _ (by decide),read_put _ _ _,?_⟩,?_⟩
  all_goals simp (disch := decide) only [d,b,a,stage,regStep,read_put_other,wordRegs,f.sp]

theorem branchNE (s : RAMMachine) (pc v : Address)
    (atPC : s.regs.get? .PC = some pc) (val : s.regs.get? .x10 = some v)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) (8#13)) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeSite (.C_BNEZ (4, cr 2))).run s =
      .ok (.Retire_Success ()) (if v = 0 then s else put s .nextPC (pc + 8)) := by
  change (execute_BTYPE 8#13 (r 0) (r 10) .BNE).run s = _
  have zero : (rX_bits (r 0)).run s = .ok (0#64) s := rfl
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE,run_bind,read10 s v val,zero,run_pure,run_read s .PC pc atPC,jump]
  by_cases h : v = 0#64 <;>
    simp [h,run_pure,run_bind,run_read s .PC pc atPC,jump,RETIRE_SUCCESS]
  rfl

end Quic.StateSize.RISCV64
