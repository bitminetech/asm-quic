import Proofs.QuicStreamOutRecordArea
import Expected.QuicStreamOutARM64RecordCall
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutARM64GateImage
import Proofs.QuicStreamOutARM64RecordSetup

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

variable {c : Control}
open Quic.StreamFree.Registered (wordAt)

structure AtRecord (a : Invocation os) (m : Bytes) (c : Control) (s : Arm64.State) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)
  pc : s.pc = a.b.child .record
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  kind : reg s 0 = (refKind os.profile a.b)
  generation : reg s 1 = (a.b.stream)
  slot : reg s 2 = (refSlot os.profile a.b)
  packet : reg s 3 = (a.b.packet)
  link : reg s 30 = resume a.b (recordCall c)

theorem enterRecord (e : Loaded l a) (h : BeforeRecord a m n c s) :
    let t := invoke a.b (recordCall c) s
    Path engine os.profile a.b [callEvent a.b (recordCall c)] s t ∧ AtRecord a m c t := by
  intro t
  have act := h.active
  have path := invokePath (recordCall c) e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have pc : t.pc = a.b.child .record := congrArg a.b.child (recordKind c)
  exact ⟨path,act.frame,h.bank,pc,act.live,act.sp.trans top.symm,h.kind,h.generation,h.slot,h.packet,rfl⟩

theorem AtRecord.inputs (h : AtRecord a m c s) :
    wordAt (bytes s.mem) (refKind os.profile a.b) = c.kind ∧
    wordAt (bytes s.mem) (refSlot os.profile a.b) = a.b.q.slot.toBitVec.setWidth 64 := by
  have kind : (bodyStart os.profile + refKindOffset os.profile,c.kind) ∈ refSlots a c := by
    cases os <;> exact List.mem_cons_of_mem _ List.mem_cons_self
  have slot : (bodyStart os.profile + refSlotOffset os.profile,a.b.q.slot.toBitVec.setWidth 64) ∈ refSlots a c := by
    cases os <;> exact List.mem_cons_self
  exact ⟨h.bank.value _ _ kind,h.bank.value _ _ slot⟩

theorem AtRecord.controls (h : AtRecord a m c s) :
    Installed os.profile a.b m (bytes s.mem) (controlSlots a) :=
  h.bank.drop.drop

end Quic.StreamOut.ARM64
