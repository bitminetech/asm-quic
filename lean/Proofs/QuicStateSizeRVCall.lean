import Proofs.QuicStateSizeRVExtents
import Proofs.QuicStreamDropRxRISCV64Step
import Proofs.QuicLayoutRVReplay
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


theorem locations (e : Entry c n) :
    c.child.actualEntry = c.base - 304 ∧ c.child.actualCall = c.base + 52 := by
  rw [e.atBase,c.child.entryIdentity,c.child.callIdentity,n.entryIdentity,e.dispatch.layout,
    e.dispatch.nested,e.dispatch.slide,e.dispatch.symbol]
  simp only [Quic.Layout.Registered.linkedEntry,Registered.childSite,Registered.dispatch]
  bv_omega

structure AtLayout (c : Context) (n : Load .linuxRV) (s : RAMMachine) : Prop extends Args c s where
  ok : StateOK c n s 13 false
  pc : s.regs.get? .PC = some c.child.actualEntry
  ra : s.regs.get? .x1 = some (c.base + 56)
  sp : s.regs.get? .x2 = some (stackBase c)

theorem call (e : Entry c n) (f : Ready c n s 13 52 false) (args : Args c s) :
    ∃ t, Fetched c.base s [(atSite c.base 52,none,none)] t ∧ AtLayout c n t := by
  let u := stage c s 52 4
  let v := put (put u .nextPC c.child.actualEntry) .x1 (atSite c.base 56)
  let t := put v .PC c.child.actualEntry
  have fu := f.toStateOK.nextPC 52 4
  have fv : StateOK c n v 13 false := (fu.putReg .nextPC _ (by decide)).putReg .x1 _ (by decide)
  have target : atSite c.base 52 + sign_extend (m := 64) (-356 : BitVec 21) = c.child.actualEntry := by
    change atSite c.base 52 + (-356 : Address) = _
    rw [(locations e).1,atSite]; bv_omega
  have align : Sail.BitVec.access (atSite c.base 52 + sign_extend (m := 64) (-356 : BitVec 21)) 0 = 0#1 := by
    rw [target]
    simpa using e.childAligned 0 (by decide)
  have dec : DecodedAt c s 52 4 (.JAL (-356,r 1)) := by
    refine .full _ (by decide) ?_
    rw [wordAt _ _ _ (by decide)]; exact decode52 s (noLanding e f.stable)
  have effect : (executeSite (.JAL (-356,r 1))).run u = .ok (.Retire_Success ()) v := by
    have pc : u.regs.get? .PC = some (atSite c.base 52) :=
      (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
    have h := Quic.StreamDropRx.RISCV64.callEffect u _ (atSite c.base 56) (-356) pc
      (read_put _ _ _) align (zca e fu.stable)
    rw [target] at h
    exact h
  have npc : v.regs.get? .nextPC = some c.child.actualEntry :=
    (read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _)
  have obs : observeAt c.base s = some (atSite c.base 52,none,none) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt c.base 52 (by decide)]
    rfl
  refine ⟨t,.next obs (retireAt e f.stable f.pc (by decide) dec effect npc) (.done _),
    ⟨⟨?_,?_,?_,?_,args.len,args.size⟩,fv.putReg .PC _ (by decide),read_put _ _ _,?_,?_⟩⟩
  all_goals simp (disch := decide) only [t,v,u,stage,read_put_other,read_put,args.saved,
    args.config,args.extents,args.layout,f.sp]
  rfl

def prefixTrace (c : Context) := preTrace c ++ startTrace c ++ extentTrace c ++ [(atSite c.base 52,none,none)]

theorem setup (e : Entry c n) :
    ∃ t, Fetched c.base c.entry (prefixTrace c) t ∧ AtLayout c n t := by
  obtain ⟨a,ta,fa,ctx,dest⟩ := prologue e
  obtain ⟨b,tb,fb,saved,config,ptr,out,size⟩ := prepare e fa ctx dest
  obtain ⟨d,td,fd,args⟩ := extents e fb saved config ptr out size
  obtain ⟨t,run,ok⟩ := call e fd args
  exact ⟨t,((ta.append tb).append td).append run,ok⟩

end Quic.StateSize.RISCV64
