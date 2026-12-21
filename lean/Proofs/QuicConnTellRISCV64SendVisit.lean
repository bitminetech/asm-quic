import Proofs.QuicConnTellRISCV64VisitBack
import Proofs.QuicConnTellVisitResult

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


variable {z : VisitLinks .linuxRV} {prior : List Nat} {x : Stream} {xs : List Stream}
    {m : Bytes} {slots : List (Nat × Address)} {tx : Nat → List Nat} {q : Request} {c : Cursor}

def sendLog (a : Invocation) (z : VisitLinks .linuxRV) (rest : Children RAMMachine) (log : VisitLog) :
    List (Observation (visitChildren a z rest).Log) :=
  [.step (callEvent a.b .visit),.nested .streamTell (.inl log)]

theorem sendVisit (e : Loaded l a) (image : VisitImage a z) (rest : Children RAMMachine)
    (args : VisitArgs l a s) (ptr : HasWord s 18 (successor xs))
    (src : Walking a.b m q c prior (x::xs) tx)
    (bank : Installed .linuxRV a.b m (bytes a s) (visitSlots .linuxRV a.b m x.index slots))
    (fresh : VisitSpace .linuxRV slots) :
    ∃ log t, Route engine .linuxRV a.b (visitChildren a z rest) (sendLog a z rest log) s t ∧
      Active l a t 310 ∧ HasWord t 18 (successor xs) ∧
      Installed .linuxRV a.b (bytes a t) (bytes a t) slots ∧
      VisitSeen a z prior x.index (xs.map Stream.index) (tx x.index) (StreamFree.shape src.heap)
        (call q x).mask (prepare c x).mask log ∧
      visitWeight log ≤ StreamTell.Registered.executionBudget (z.args a.b a.calls prior x xs) (tx x.index) x.queue ∧
      Nonempty (VisitResult .linuxRV a.b a.calls z m (bytes a t) q c prior x xs tx src) := by
  obtain ⟨path,launched⟩ := launch .visit e args.active bank image.aligned
  have k := args.start e launched
  have stage := src.stage e.geometry launched.bank
  obtain ⟨log,t,run,seen,bound,abi,delivered,⟨step⟩,fr⟩ :=
    k.execute e image rest (src.installed e.geometry launched.bank) stage
  obtain ⟨back,next⟩ := args.back (z := z) (prior := prior) (x := x) (xs := xs)
    (tx := tx x.index) e ptr launched abi
  refine ⟨log,t,?_,back,next,fr.installed (x := x) e.geometry launched.bank fresh,seen,bound,
    src.visitResult e.geometry launched.bank stage delivered step fr⟩
  exact (Route.block (c := visitChildren a z rest) path (callScope e .visit)).append run

end Quic.ConnTell.RISCV64
