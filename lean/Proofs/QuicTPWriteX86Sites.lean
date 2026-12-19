import Proofs.QuicTPWriteDeposit
import Proofs.QuicTPWriteX86Field

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

variable {load : Load os.profile} {x w : Address}

theorem Framed.word (e : Loaded load a) (f : Framed a s)
    (allowed : inside (buffers a).arena x 8 ∨
      inside ((buffers a).scratch os.profile) x 8)
    (store : t.mem = s.mem.writeSize .q x w) : Framed a t := by
  apply f.extend
  rw [store]
  exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inr allowed) hi)

theorem store_at (e : Loaded load a) (f : Framed a s)
    (ok : inside (buffers a).arena x 8 ∨ inside ((buffers a).scratch os.profile) x 8)
    (store : t.mem = s.mem.writeSize .q x w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) x w := by
  have fit : x.toNat + 8 ≤ 2^64 :=
    ok.elim (fun x => subvalid e.geometry.state x) (fun x => subvalid e.geometry.scratch x)
  exact ⟨Framed.word e f ok store, by rw [store]; exact store8_bytes _ _ _ fit⟩

def putBegin (k : Fin 6) : Nat := [42, 124, 206, 288, 370, 452][k.val]!

def displacement (k : Fin 6) : BitVec 64 :=
  ([-402, -484, -566, -648, -730, -812] : List (BitVec 64))[k.val]!

theorem toPut (e : Loaded l a) (k : Fin 6) :
    a.b.entry + BitVec.ofNat 64 (putBegin k + 35) + 5 + displacement k = a.b.child .integer := by
  have all : ∀ k : Fin 6, (callSite os.profile k).entry - (linkMap os.profile).entry =
      BitVec.ofNat 64 (putBegin k + 35) + 5 + displacement k := by
    cases os <;> decide +kernel
  have child := e.located.child k
  rw [show (callSite os.profile k).kind = .integer by cases (callSite os.profile k).kind; rfl] at child
  rw [child,(a.calls k).entryIdentity,(e.link k).1,(e.link k).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (BitVec.ofNat 64 (putBegin k + 35))]
  exact slide _ _ _ _ (all k)

theorem fromPut (e : Loaded l a) (k : Fin 6) :
    continuation (a.calls k) = a.b.entry + BitVec.ofNat 64 (putBegin k + 40) := by
  rw [e.resumeAddress]
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem putAt0 (e : Loaded l a) (h : At a s (putBegin k + 0)) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩] s (op48897c2438 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site12 e h
  · exact site32 e h
  · exact site52 e h
  · exact site72 e h
  · exact site92 e h
  · exact site112 e h

theorem putAt5 (e : Loaded l a) (h : At a s (putBegin k + 5)) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (op4889742420 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site13 e h
  · exact site33 e h
  · exact site53 e h
  · exact site73 e h
  · exact site93 e h
  · exact site113 e h

theorem putAt10 (e : Loaded l a) (h : At a s (putBegin k + 10)) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩] s (op4889542428 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site14 e h
  · exact site34 e h
  · exact site54 e h
  · exact site74 e h
  · exact site94 e h
  · exact site114 e h

theorem putAt15 (e : Loaded l a) (h : At a s (putBegin k + 15)) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (op488d7c2420 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site15 e h
  · exact site35 e h
  · exact site55 e h
  · exact site75 e h
  · exact site95 e h
  · exact site115 e h

theorem putAt20 (e : Loaded l a) (h : At a s (putBegin k + 20)) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site16 e h
  · exact site36 e h
  · exact site56 e h
  · exact site76 e h
  · exact site96 e h
  · exact site116 e h

theorem putAt25 (e : Loaded l a) (h : At a s (putBegin k + 25)) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site17 e h
  · exact site37 e h
  · exact site57 e h
  · exact site77 e h
  · exact site97 e h
  · exact site117 e h

theorem putAt30 (e : Loaded l a) (h : At a s (putBegin k + 30)) :
   Runs a [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩] s (op488d4c2440 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site18 e h
  · exact site38 e h
  · exact site58 e h
  · exact site78 e h
  · exact site98 e h
  · exact site118 e h

def callWriter (k : Fin 6) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(displacement k)}

theorem putAt35 (e : Loaded l a) (h : At a s (putBegin k + 35))
    (h1 : canonical (s.rip+5+(displacement k)) = true) :
    Runs a [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (callWriter k s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site19 e h h1
  · exact site39 e h h1
  · exact site59 e h h1
  · exact site79 e h h1
  · exact site99 e h h1
  · exact site119 e h h1

end Quic.TPWrite.X86_64
