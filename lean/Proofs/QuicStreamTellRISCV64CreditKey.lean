import Proofs.QuicStreamTellRISCV64CreditRun
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

theorem creditEntry (e : Loaded l a) :
    (a.calls (creditSite .linuxRV)).actualEntry = a.b.child .credit := by
  have eq : a.b.child .credit = (a.calls (creditSite .linuxRV)).actualEntry := Call.credit.target e.located
  rw [eq]

theorem creditResume (a : Invocation) :
    Quic.StreamCredit.returnPC (a.calls (creditSite .linuxRV)) = continuation (a.calls (creditSite .linuxRV)) := by
  rfl

theorem AtCredit.key (k : AtCredit a m s) (e : Loaded l a) (view : Snapshot a.b m q state) :
    creditPublic a s = creditKey .linuxRV a.b a.calls q state := by
  have g := e.geometry
  have eq (v) (hit : v ∈ Quic.StreamCredit.readAddresses (creditArgs a.b)) :
      (fun v => mappedBytes (mapping a s) v 8) v = wordAt (bytes a s) v := by
    have fit : v.toNat+8 ≤ 2^64 := subvalid g.state (g.creditRead hit).1
    exact mappedWord (a := a) (s := s) fit rfl
  obtain ⟨sc,win⟩ := view.creditInput g k.launched.bank (fun v => mappedBytes (mapping a s) v 8) eq
  change Quic.StreamCredit.RISCV64.publicKey (a.calls (creditSite .linuxRV)) (creditGuest a s) = _
  unfold Quic.StreamCredit.RISCV64.publicKey
  rw [creditEntry e,creditResume,creditGuest]
  dsimp only
  rw [sc,win]
  rfl

theorem CreditSeen.pair {other : Invocation} {q' : Request} {state' : Quic.StreamTell.State}
    {log log' : CreditLog} (one : CreditSeen a q state log) (two : CreditSeen other q' state' log')
    (same : a.b = other.b) (links : a.calls = other.calls)
    (windows : q.windows = q'.windows) (credit : state.credit = state'.credit) :
    log = log' := by
  obtain ⟨s,t,⟨e,h⟩,first⟩ := one.trace
  obtain ⟨u,v,⟨d,j⟩,last⟩ := two.trace
  have eq : creditPublic a s = creditPublic other u := by
    rw [first,last,creditKey,creditKey,same,links,windows,credit]
  exact (creditVerified).publicControlAndAddresses _ _ _ _ _ _ _ _ e d h j eq

end Quic.StreamTell.RISCV64
