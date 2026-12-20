import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86MarkFin

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {n i : Nat}

structure Billing (a : Invocation os) (s : Cpu) (i : Nat)
    (q : Quic.StreamOut.State) (job : Transfer) (n : Nat) : Prop where
  active : Active a s i q.wire.length
  snapshot : ∃ m, Installed os.profile a.b m (bytes s.mem)
    ([(bodyStart os.profile+16,BitVec.ofNat 64 job.count),
      (bodyStart os.profile+8,finWord job.fin),(bodyStart os.profile+0,BitVec.ofNat 64 job.offset)] ++ dataSlots a) ∧
    DataView os.profile a.b (bytes a.initial.mem) m q
  actual : s.regs.rax = BitVec.ofNat 64 n

theorem Billing.view (src : Billing a s i q job n) : DataAt a s i q := by
  obtain ⟨m,bank,data⟩ := src.snapshot
  exact ⟨src.active,m,bank.drop.drop.drop,data⟩

def reloadLog (_ : Profile) (_ : Buffers) : List Event := []

theorem reloadScope (e : Loaded l a) : Scoped os.profile a.b (reloadLog os.profile a.b) := .empty

theorem reload (e : Loaded l a) (src : Returned a q job .fresh ans s)
    (ok : reply ans = .sent) :
    ∃ t, Path engine os.profile a.b (reloadLog os.profile a.b) s t ∧
      Billing a t 1308 (afterFrame a.b q job ans) job ans.report.1 := by
  have h := src.active
  rw [responsePC,if_pos ok,rejoinPC] at h
  have bank := src.saved.drop.drop.drop.drop.drop
  exact ⟨s,.nil _,h,⟨_,bank,src.data⟩,src.count ok⟩

end Quic.StreamOut.X86_64
