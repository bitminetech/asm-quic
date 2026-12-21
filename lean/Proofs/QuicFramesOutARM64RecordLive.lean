import Proofs.QuicFramesOutRecordSlots
import Expected.QuicFramesOutARM64RecordCall
import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutARM64GateImage
import Proofs.QuicFramesOutARM64WriteCrypto

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

variable {c : Address}
open Quic.StreamFree.Registered (wordAt)

def refSlots (a : Invocation os) (c : Address) := (88,c)::(80,(1 : Address))::dataSlots a

structure BeforeRecord (a : Invocation os) (m : Bytes) (n : Nat)
    (c : Address) (s : Arm64.State) : Prop where
  active : Active a s (callOffset Call.cryptoRecord) n
  bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)
  packet : reg s 0 = (a.b.packet)
  kind : reg s 1 = (refKind os.profile a.b)

structure AtRecord (a : Invocation os) (m : Bytes) (c : Address) (s : Arm64.State) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)
  pc : s.pc = a.b.child .record
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  packet : reg s 0 = (a.b.packet)
  kind : reg s 1 = (refKind os.profile a.b)
  link : reg s 30 = resume a.b Call.cryptoRecord

theorem enterRecord (e : Loaded l a) (h : BeforeRecord a m n c s) :
    let t := invoke a.b Call.cryptoRecord s
    Path engine os.profile a.b [callEvent a.b Call.cryptoRecord] s t ∧ AtRecord a m c t := by
  intro t
  obtain ⟨path,r⟩ := launch .cryptoRecord e h.active h.bank
  exact ⟨path,r.frame,r.bank,r.pc,r.live,r.sp,h.packet,h.kind,r.link⟩

theorem AtRecord.inputs (h : AtRecord a m c s) :
    wordAt (bytes s.mem) (refKind os.profile a.b) = (1 : Address) ∧
    wordAt (bytes s.mem) (refValue os.profile a.b) = c := by
  have kind : (bodyStart os.profile + refKindOffset os.profile,(1 : Address)) ∈ refSlots a c := by
    cases os <;> exact List.mem_cons_of_mem _ List.mem_cons_self
  have slot : (bodyStart os.profile + refValueOffset os.profile,c) ∈ refSlots a c := by
    cases os <;> exact List.mem_cons_self
  exact ⟨h.bank.value _ _ kind,h.bank.value _ _ slot⟩

theorem AtRecord.controls (h : AtRecord a m c s) :
    Installed os.profile a.b m (bytes s.mem) (dataSlots a) :=
  h.bank.drop.drop

end Quic.FramesOut.ARM64
