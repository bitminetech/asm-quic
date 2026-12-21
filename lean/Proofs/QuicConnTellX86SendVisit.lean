import Proofs.QuicConnTellX86VisitBack
import Proofs.QuicConnTellVisitResult

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


variable {z : VisitLinks os.profile} {prior : List Nat} {x : Stream} {xs : List Stream}
    {m : Bytes} {slots : List (Nat × Address)} {tx : Nat → List Nat} {q : Request} {c : Cursor}

def sendLog (a : Invocation os) (z : VisitLinks os.profile) (rest : Children Cpu) (log : VisitLog) :
    List (Observation (visitChildren a z rest).Log) :=
  [.step (callEvent os.profile a.b .visit),.nested .streamTell (.inl log)]

theorem sendVisit (e : Loaded l a) (image : VisitImage a z) (rest : Children Cpu)
    (args : VisitArgs a s) (ptr : s.regs.rbp = (successor xs))
    (src : Walking a.b m q c prior (x::xs) tx)
    (bank : Installed os.profile a.b m (bytes s.mem) (visitSlots os.profile a.b m x.index slots))
    (fresh : VisitSpace os.profile slots) :
    ∃ log t, Route engine os.profile a.b (visitChildren a z rest) (sendLog a z rest log) s t ∧
      Active a t 397 ∧ t.regs.rbp = (successor xs) ∧
      Installed os.profile a.b (bytes t.mem) (bytes t.mem) slots ∧
      VisitSeen a z prior x.index (xs.map Stream.index) (tx x.index) (StreamFree.shape src.heap)
        (call q x).mask (prepare c x).mask log ∧
      visitWeight log ≤ StreamTell.Registered.executionBudget (z.args a.b a.calls prior x xs) (tx x.index) x.queue ∧
      Nonempty (VisitResult os.profile a.b a.calls z m (bytes t.mem) q c prior x xs tx src) := by
  have dest : canonical (a.b.child .streamTell) = true := by
    apply (image.executable _ _).2
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < (StreamTell.Registered.fetchImage os.profile).length;cases os <;> decide)⟩
  obtain ⟨path,launched⟩ := launch .visit e args.active bank dest
  have k := args.start e launched
  have stage := src.stage e.geometry launched.bank
  obtain ⟨log,t,run,seen,bound,abi,delivered,⟨step⟩,fr⟩ :=
    k.execute e image rest (src.installed e.geometry launched.bank) stage
  obtain ⟨back,next⟩ := args.back (z := z) (prior := prior) (x := x) (xs := xs)
    (tx := tx x.index) e ptr launched abi fr
  refine ⟨log,t,?_,back,next,fr.installed (x := x) e.geometry launched.bank fresh,seen,bound,
    src.visitResult e.geometry launched.bank stage delivered step fr⟩
  exact (Route.block (c := visitChildren a z rest) path (callScope e .visit)).append run

end Quic.ConnTell.X86_64
