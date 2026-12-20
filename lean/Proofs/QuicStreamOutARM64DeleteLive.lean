import Expected.QuicStreamOutARM64RemoveCall
import Proofs.QuicStreamOutARM64DeleteSetup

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

open Quic.StreamFree.Registered (wordAt)

structure AtDelete (a : Invocation os) (m : Bytes) (s : Arm64.State) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (deleteSlots a)
  pc : s.pc = a.b.child .remove
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  list : reg s 0 = listBase a.b
  arg : reg s 1 = cell os.profile a.b 0
  link : reg s 30 = resume a.b .remove

theorem enterDelete (e : Loaded l a) (h : BeforeDelete a m n s) :
    let t := invoke a.b .remove s
    Path engine os.profile a.b [callEvent a.b .remove] s t ∧ AtDelete a m t := by
  intro t
  have act := h.active
  have path := invokePath .remove e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have pc : t.pc = a.b.child .remove := rfl
  exact ⟨path,act.frame,h.bank,pc,act.live,act.sp.trans top.symm,h.list,h.arg,rfl⟩

theorem AtDelete.inputs (h : AtDelete a m s) :
    wordAt (bytes s.mem) (cell os.profile a.b 0) = 0 ∧
    wordAt (bytes s.mem) (cell os.profile a.b 0+8) = 4 := by
  have upper : cell os.profile a.b 0+8 = cell os.profile a.b 8 := by
    unfold cell; rw [BitVec.add_assoc]; rfl
  rw [upper]
  exact ⟨h.bank.value _ _ (List.mem_cons_of_mem _ List.mem_cons_self),
    h.bank.value _ _ List.mem_cons_self⟩

theorem AtDelete.saved (h : AtDelete a m s) :
    Installed os.profile a.b m (bytes s.mem) (dataSlots a) :=
  h.bank.drop.drop

end Quic.StreamOut.ARM64
