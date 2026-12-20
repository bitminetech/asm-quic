import Proofs.QuicTPReadX86PublishToken

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



def flagLog (b : Buffers) : List Event :=
  [⟨b.entry+1406,8,[(.read,fieldAddr b 72,8),(.write,fieldAddr b 72,8)]⟩]

theorem setFlag (e : Loaded l a) (c : Children Cpu) (h : CommitAt a s 1406)
    (mem : BeforeFlag a.b (bytes a.initial.mem) (bytes s.mem) q) (ok : q.token = some v) :
    ∃ t, Route engine os.profile a.b c ((flagLog a.b).map Observation.step) s t ∧
      CommitAt a t 1414 ∧ BeforeTx a.b (bytes a.initial.mem) (bytes t.mem) q := by
  have g := e.geometry
  have path : Path engine os.profile a.b (flagLog a.b) s (outputOp7 s) := by
    simpa [observe,h.pc,h.conn,Ea.addr,Ea.offset,Regs.get,Size.bytes,flagLog,fieldAddr] using
      outputOpStep7 e h.frame h.live h.pc
  have access := g.connectionRead (d := 72) (by decide)
  have w : writes os.profile a.b (fieldAddr a.b 72) 8 := .inl access
  have scope : Scoped os.profile a.b (flagLog a.b) := by
    refine .cons (g.observed (d := 1406) (by rw [size os];decide) (by decide) ?_) .empty
    intro x mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact Or.inl access
    exact singleAccess (x := (.write,fieldAddr a.b 72,8)) w _ mem
  have eq : (outputOp7 s).mem = s.mem.writeSize .q (fieldAddr a.b 72)
      (wordAt (bytes s.mem) (fieldAddr a.b 72) ||| 65536) := by
    change s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) ||| 65536) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+72).toNat+8 ≤ 2^64 from g.connectionFit (d := 72) (by decide))]
    rfl
  obtain ⟨ft,store⟩ := store_at e h.frame w eq
  refine ⟨_,.block path scope,⟨ft,h.live,?_,h.sp,h.conn,h.df,h.ambient,
    h.bankKeep e (written_record g (d := 72) (by decide) store).1⟩,mem.finish g ok store⟩
  change s.rip + 8 = _
  rw [h.pc,BitVec.add_assoc];rfl

def publishTokenLog (p : Profile) (b : Buffers) (present : Bool) :=
  tokenBitLog p b ++ (if present then sendTokenLog p b ++ flagLog b else [])

theorem publishToken (e : Loaded l a) (c : Children Cpu) (h : CommitAt a s 1382)
    (src : s.regs.rsi = cell os.profile a.b 168) (mem : LimitsReady a m s q) :
    ∃ t, Route engine os.profile a.b c
      ((publishTokenLog os.profile a.b q.token.isSome).map Observation.step) s t ∧
      CommitAt a t 1414 ∧ BeforeTx a.b (bytes a.initial.mem) (bytes t.mem) q := by
  obtain ⟨u,r0,h0,src0,mem0⟩ := tokenBit e c h src mem
  cases ok : q.token with
  | none =>
    rw [ok] at h0
    refine ⟨u,?_,h0,mem0.noToken ok⟩
    simpa [publishTokenLog] using r0
  | some v =>
    rw [ok] at h0
    obtain ⟨w,r1,h1,before⟩ := sendToken e c h0 src0 mem0 ok
    obtain ⟨t,r2,h2,done⟩ := setFlag e c h1 before ok
    refine ⟨t,?_,h2,done⟩
    simp only [publishTokenLog,Option.isSome_some,if_true,List.map_append]
    exact r0.append (r1.append r2)

end Quic.TPRead.X86_64
