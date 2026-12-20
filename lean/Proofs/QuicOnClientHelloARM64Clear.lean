import Proofs.QuicOnClientHelloARM64Error

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Arm64

def clearLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[]⟩]

def opening (p : Profile) (b : Buffers) := (firstEvent b :: initLog p b) ++ clearLog p b

theorem cleared (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      ((opening os.profile a.b).map Observation.step) a.initial t ∧
    Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
    t.sp = a.b.fp os.profile ∧ t.pc = a.b.entry + 48 ∧
    reg t 19 = a.b.connection ∧ reg t 0 = a.b.start ∧ reg t 1 = a.b.stop ∧ reg t 22 = a.b.stop ∧
    reg t 28 = a.b.work ∧ reg t 20 = a.b.tls ∧ reg t 27 = a.b.stateBase ∧ reg t 23 = 0 ∧
    reg t 24 = 0 ∧ reg t 26 = 0 ∧ t.status = .Running ∧
    t.vregs = a.initial.vregs ∧ reg t 18 = reg a.initial 18 := by
  have g := e.geometry
  have sc : Scoped os.profile a.b (clearLog os.profile a.b) := by
    refine Scoped.cons (g.observed (d := 40) (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 44) (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  obtain ⟨u,init,f,m,sp,pc,conn,start,stop,limit,work,tls,base,flags,live,amb⟩ := prologue e c
  let v := inst40 u
  let w := inst44 v
  have p : v.pc = a.b.entry + 44 := by
    change u.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have q : w.pc = a.b.entry + 48 := by
    change v.pc+4 = _
    rw [p,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (clearLog os.profile a.b) u w :=
    (at_inst40 e f live pc).append (at_inst44 (s := v) e f live p)
  exact ⟨w,init.append (.block path sc),f,m,sp,q,conn,start,stop,limit,work,tls,base,flags,rfl,rfl,live,amb⟩

end Quic.OnClientHello.ARM64
