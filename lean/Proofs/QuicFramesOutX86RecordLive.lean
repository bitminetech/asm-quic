import Proofs.QuicFramesOutRecordSlots
import Expected.QuicFramesOutX86RecordCall
import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutX86GateImage
import Proofs.QuicFramesOutX86WriteCrypto

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

variable {c : Address}
open Quic.StreamFree.Registered (wordAt)

def refSlots (a : Invocation os) (c : Address) := (120,c)::(112,(1 : Address))::dataSlots a

structure BeforeRecord (a : Invocation os) (m : Bytes) (n : Nat)
    (c : Address) (s : Cpu) : Prop where
  active : Active a s (callOffset Call.cryptoRecord) n
  bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)
  packet : s.regs.rdi = (a.b.packet)
  kind : s.regs.rsi = (refKind os.profile a.b)

structure AtRecord (a : Invocation os) (m : Bytes) (c : Address) (s : Cpu) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)
  pc : s.rip = a.b.child .record
  live : s.ms = none
  sp : s.regs.rsp = childSP os.profile a.b
  packet : s.regs.rdi = (a.b.packet)
  kind : s.regs.rsi = (refKind os.profile a.b)
  link : s.mem.readSize .q s.regs.rsp = resume a.b Call.cryptoRecord

theorem enterRecord (e : Loaded l a) (z : RecordImage a) (h : BeforeRecord a m n c s) :
    let t := invoke a.b Call.cryptoRecord s
    Path engine os.profile a.b [callEvent os.profile a.b Call.cryptoRecord] s t ∧ AtRecord a m c t := by
  intro t
  have dest : canonical (a.b.child Call.cryptoRecord.kind) = true := by
    apply (z.executable _ _).2
    simp [refCode,Region.Contains,Call.kind]
    cases os <;> decide
  obtain ⟨path,r⟩ := launch .cryptoRecord e h.active h.bank dest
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

end Quic.FramesOut.X86_64
