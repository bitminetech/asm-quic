import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Status

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

def returnLog (p : Buffers) := publishLog p ++ successLog p

theorem returnOutcome (e : Loaded load a) {m : Bytes} {next error : Nat}
    (q : Reply a m next error s) (pc : At a s 584) :
    ∃ t, Runs a (returnLog a.b) s t ∧ Done 0 a (report a.b m error next) t := by
  obtain ⟨u,r,qu,pu⟩ := publish e q pc
  obtain ⟨t,b,out⟩ := success e qu pu
  exact ⟨t,r.append b,out⟩

def commitLog (p : Buffers) := saveFloorLog p ++ acceptedLog p ++ returnLog p

theorem commitReturn (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Committing a h d id m s) (pc : At a s 560) :
    ∃ t, Runs a (commitLog a.b) s t ∧ Done 0 a
      (report a.b (saveDecision a.b m (max d.floor h.prior) id) 0 (h.cursor+1+h.size+16)) t := by
  obtain ⟨u,r,qu,pu⟩ := saveFloor e q pc
  obtain ⟨v,b,qv,pv⟩ := accepted e qu pu
  obtain ⟨t,c,out⟩ := returnOutcome e qv pv
  exact ⟨t,(r.append b).append c,out⟩

theorem keepReturn (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat}
    (q : Endpoint a h d s (.keep id)) :
    ∃ t, Runs a (commitLog a.b) s t ∧ Done 0 a
      (report a.b (saveDecision a.b (original a) (max d.floor h.prior) id) 0
        (h.cursor+1+h.size+16)) t :=
  commitReturn e q.1.committing q.2

def limitLog (p : Buffers) := limitErrorLog p ++ returnLog p

theorem limitReturn (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Endpoint a h d s .limit) :
    ∃ t, Runs a (limitLog a.b) s t ∧ Done 0 a
      (report a.b (original a) 9 (h.cursor+1+h.size+16)) t := by
  have c : Outcome a (original a) (h.cursor+1+h.size+16) s :=
    ⟨q.1.base,q.1.output,q.1.next⟩
  obtain ⟨u,r,qu,pu⟩ := limitError e c q.2
  obtain ⟨t,b,out⟩ := returnOutcome e qu pu
  exact ⟨t,r.append b,out⟩

def protocolLog (p : Buffers) := protocolErrorLog p ++ returnLog p

theorem protocolReturn (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Endpoint a h d s .protocol) :
    ∃ t, Runs a (protocolLog a.b) s t ∧ Done 0 a
      (report a.b (original a) 10 (h.cursor+1+h.size+16)) t := by
  have c : Outcome a (original a) (h.cursor+1+h.size+16) s :=
    ⟨q.1.base,q.1.output,q.1.next⟩
  obtain ⟨u,r,qu,pu⟩ := protocolError e c q.2
  obtain ⟨t,b,out⟩ := returnOutcome e qu pu
  exact ⟨t,r.append b,out⟩

end Quic.FrameNewCid.ARM64
