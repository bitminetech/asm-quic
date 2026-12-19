import Proofs.QuicTPWriteDeposit
import Proofs.QuicTPWriteARM64Field

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

variable {load : Load os.profile} {x w : Address}

theorem Framed.word (e : Loaded load a) (f : Framed a s)
    (allowed : inside (buffers a).arena x 8 ∨
      inside ((buffers a).scratch os.profile) x 8)
    (store : t.mem = s.mem.write64 x w) : Framed a t := by
  apply f.extend
  rw [store]
  exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inr allowed) hi)

theorem store_at (e : Loaded load a) (f : Framed a s)
    (ok : inside (buffers a).arena x 8 ∨ inside ((buffers a).scratch os.profile) x 8)
    (store : t.mem = s.mem.write64 x w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) x w := by
  have fit : x.toNat + 8 ≤ 2^64 :=
    ok.elim (fun x => subvalid e.geometry.state x) (fun x => subvalid e.geometry.scratch x)
  exact ⟨Framed.word e f ok store, by rw [store]; exact store8_bytes _ _ _ fit⟩

def putBegin (k : Fin 6) : Nat := [56, 132, 208, 284, 360, 436][k.val]!

def displacement (k : Fin 6) : BitVec 64 :=
  ([-480, -556, -632, -708, -784, -860] : List (BitVec 64))[k.val]!

theorem toPut (e : Loaded l a) (k : Fin 6) :
    a.b.entry + BitVec.ofNat 64 (putBegin k + 24) + displacement k = a.b.child .integer := by
  have all : ∀ k : Fin 6, (callSite os.profile k).entry - (linkMap os.profile).entry =
      BitVec.ofNat 64 (putBegin k + 24) + displacement k := by
    cases os <;> decide +kernel
  have child := e.located.child k
  rw [show (callSite os.profile k).kind = .integer by cases (callSite os.profile k).kind; rfl] at child
  rw [child,(a.calls k).entryIdentity,(e.link k).1,(e.link k).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  exact slide _ _ _ _ (all k)

theorem fromPut (e : Loaded l a) (k : Fin 6) :
    continuation (a.calls k) = a.b.entry + BitVec.ofNat 64 (putBegin k + 28) := by
  rw [e.resumeAddress]
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem putAt0 (e : Loaded l a) (h : At a s (putBegin k + 0))
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+24) 8 = true) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 0),4,(observe (buffers a).entry 14 s).data⟩] s (opf9000fe0 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site14 e h h0 h1
  · exact site33 e h h0 h1
  · exact site52 e h h0 h1
  · exact site71 e h h0 h1
  · exact site90 e h h0 h1
  · exact site109 e h h0 h1

theorem putAt4 (e : Loaded l a) (h : At a s (putBegin k + 4))
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite s.sp 8 = true)
    (h2 : s.mem.canWrite (s.sp+8) 8 = true) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 4),4,(observe (buffers a).entry 15 s).data⟩] s (opa9000be1 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site15 e h h0 h1 h2
  · exact site34 e h h0 h1 h2
  · exact site53 e h h0 h1 h2
  · exact site72 e h h0 h1 h2
  · exact site91 e h h0 h1 h2
  · exact site110 e h h0 h1 h2

theorem putAt8 (e : Loaded l a) (h : At a s (putBegin k + 8)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 8),4,(observe (buffers a).entry 16 s).data⟩] s (op910003e0 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site16 e h
  · exact site35 e h
  · exact site54 e h
  · exact site73 e h
  · exact site92 e h
  · exact site111 e h

theorem putAt12 (e : Loaded l a) (h : At a s (putBegin k + 12)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 12),4,(observe (buffers a).entry 17 s).data⟩] s (op910023e1 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site17 e h
  · exact site36 e h
  · exact site55 e h
  · exact site74 e h
  · exact site93 e h
  · exact site112 e h

theorem putAt16 (e : Loaded l a) (h : At a s (putBegin k + 16)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 16),4,(observe (buffers a).entry 18 s).data⟩] s (op910043e2 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site18 e h
  · exact site37 e h
  · exact site56 e h
  · exact site75 e h
  · exact site94 e h
  · exact site113 e h

theorem putAt20 (e : Loaded l a) (h : At a s (putBegin k + 20)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 20),4,(observe (buffers a).entry 19 s).data⟩] s (op910083e3 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site19 e h
  · exact site38 e h
  · exact site57 e h
  · exact site76 e h
  · exact site95 e h
  · exact site114 e h

def callWriter (k : Fin 6) (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(displacement k)}

theorem putAt24 (e : Loaded l a) (h : At a s (putBegin k + 24)) :
   Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 24),4,(observe (buffers a).entry 20 s).data⟩] s (callWriter k s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site20 e h
  · exact site39 e h
  · exact site58 e h
  · exact site77 e h
  · exact site96 e h
  · exact site115 e h

end Quic.TPWrite.ARM64
