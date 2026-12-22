import Proofs.QuicReseedARM64Restore
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

def trace (base : Address) (s : State) (obs : List Crypto.ARM64.Imported.InstructionObservation) : Trace :=
  ⟨saveTrace base s.sp, prefixLog base (block s) (key s) (entropy s), obs, [⟨base+100,4,[]⟩],
    restoreTrace (base+64) (saved s) (s.readReg64 .lr)⟩

theorem finish {obs} (e : Entry base delta s)
    (p : Path base delta (savePrologue base s) (prefixLog base (block s) (key s) (entropy s)) t)
    (h : Entered s t base delta) (run : HashRun (shaPC base delta) t obs u) :
    Run base delta s (trace base s obs) := by
  have b := resumed e h run
  obtain ⟨out,log,pc,status,sp,regs,mem⟩ := restore e b
  refine ⟨_,_,_,_,out,replay (prologue e),rfl,p,rfl,run,pop e b,rfl,log,rfl,pc,status,sp,regs,?_⟩
  rw [mem]
  exact ⟨b.effect,b.outside⟩

theorem equal (base delta : Address) : EqualAt base delta := by
  intro s t e f pub
  obtain ⟨a,p,h⟩ := enter e
  obtain ⟨b,q,g⟩ := enter f
  obtain ⟨u,v,obs,x,y⟩ := hashEqual (setup e h) (setup f g) (sameInputs h g pub) h.size g.size
  refine ⟨_,finish e p h x,?_⟩
  have eq : trace base s obs = trace base t obs := by
    unfold trace block saved key
    rw [pub.1,pub.2.1,pub.2.2.1,pub.2.2.2]
  rw [eq]
  exact finish f q g y

#print axioms equal
end Quic.Reseed.ARM64
