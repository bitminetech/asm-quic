import Proofs.QuicReseedRISCV64Restore


noncomputable section
namespace Quic.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Reseed.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


theorem finish {body} (e : Entry p base s perm) (path : Path base s (pre base s) t)
    (g : Entered p base s t) (run : HashRun p base s t body u) :
    Run p base s (pre base s) body (restoreLog base (stack s)) := by
  obtain ⟨out,h,result⟩ := restorePath e (resumed e g run)
  exact ⟨_,_,out,path,rfl,run,h,rfl,result⟩

theorem equal (base : Address) : EqualAt base := by
  intro p s t r q e f pub
  obtain ⟨a,before,g⟩ := enter e
  obtain ⟨b,before',h⟩ := enter f
  obtain ⟨u,x⟩ := middle e g
  obtain ⟨v,y⟩ := middle f h
  refine ⟨_,_,_,finish e before g x,?_⟩
  have sp : stack s = stack t := congrArg (fun a => a-208) pub.1
  have same : pre base s = pre base t := by
    unfold pre inputLog slot key
    rw [sp,pub.2.1,pub.2.2.2]
  rw [same,sameTrace e f g h pub,sp]
  exact finish f before' h y

#print axioms equal
end Quic.Reseed.RISCV64
