import Proofs.QuicStreamTellX86CreditRun
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

theorem creditEntry (e : Loaded l a) :
    (creditLoad os (a.calls (creditSite os.profile))).actualEntry = a.b.child .credit := by
  have eq : a.b.child .credit = (a.calls (creditSite os.profile)).actualEntry := Call.credit.target e.located
  rw [eq]
  cases os <;> rfl

theorem creditResume (a : Invocation os) :
    Quic.StreamCredit.returnPC (creditLoad os (a.calls (creditSite os.profile))) = continuation (a.calls (creditSite os.profile)) := by
  cases os <;> rfl

theorem AtCredit.args (k : AtCredit a m s) : Quic.StreamCredit.X86_64.buffers s = creditArgs a.b := by
  change Quic.StreamCredit.Buffers.mk s.regs.rdi s.regs.rsi s.regs.rdx = _
  rw [k.config,k.connection,k.stream]
  rfl

theorem AtCredit.key (k : AtCredit a m s) (e : Loaded l a) (view : Snapshot a.b m q state) :
    creditPublic a s = creditKey os.profile a.b a.calls q state := by
  have g := e.geometry
  have eq (v) (hit : v ∈ Quic.StreamCredit.readAddresses (creditArgs a.b)) :
      (s.mem.readSize .q) v = wordAt (bytes s.mem) v := by
    have fit : v.toNat+8 ≤ 2^64 := subvalid g.state (g.creditRead hit).1
    exact Quic.TPWrite.X86_64.read_word _ _ fit
  obtain ⟨sc,win⟩ := view.creditInput g k.launched.bank (s.mem.readSize .q) eq
  change Quic.StreamCredit.X86_64.publicKey (os := creditOS os) (creditLoad os (a.calls (creditSite os.profile))) s = _
  unfold Quic.StreamCredit.X86_64.publicKey
  rw [creditEntry e,creditResume,k.args,k.launched.sp]
  rw [sc,win]
  rfl

theorem CreditSeen.pair {other : Invocation os} {q' : Request} {state' : Quic.StreamTell.State}
    {log log' : CreditLog} (one : CreditSeen a q state log) (two : CreditSeen other q' state' log')
    (same : a.b = other.b) (links : a.calls = other.calls)
    (windows : q.windows = q'.windows) (credit : state.credit = state'.credit) :
    log = log' := by
  obtain ⟨s,t,⟨e,h⟩,first⟩ := one.trace
  obtain ⟨u,v,⟨d,j⟩,last⟩ := two.trace
  have eq : creditPublic a s = creditPublic other u := by
    rw [first,last,creditKey,creditKey,same,links,windows,credit]
  exact (creditVerified os).publicControlAndAddresses _ _ _ _ _ _ _ _ e d h j eq

end Quic.StreamTell.X86_64
