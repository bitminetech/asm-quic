import Proofs.QuicTPReadX86TxLoad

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


def txStoreLog (b : Buffers) : List Event :=
  [⟨b.entry+1430,7,[(.write,fieldAddr b 2112,8)]⟩]

theorem txStoreScope (e : Loaded l a) : Scoped os.profile a.b (txStoreLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1430)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,fieldAddr a.b 2112,8))
      (show writes os.profile a.b (fieldAddr a.b 2112) 8 from
        .inl (g.connectionRead (d := 2112) (by decide))))) ?_
  exact .empty


theorem txStore (e : Loaded l a) (c : Children Cpu) (h : CommitAt a s 1430)
    (mem : BeforeTx a.b (bytes a.initial.mem) (bytes s.mem) q)
    (val : s.regs.rax = BitVec.ofNat 64 q.limits.maxData)
    (inc : priorMax a.b (bytes a.initial.mem) < q.limits.maxData) :
    ∃ t, Route engine os.profile a.b c ((txStoreLog a.b).map Observation.step) s t ∧
      CommitAt a t 1437 ∧ Published a.b (bytes a.initial.mem) (bytes t.mem) q := by
  have g := e.geometry
  have path : Path engine os.profile a.b (txStoreLog a.b) s (outputOp11 s) := by
    simpa [observe,h.pc,h.conn,Ea.addr,Ea.offset,Regs.get,Size.bytes,txStoreLog,fieldAddr] using
      outputOpStep11 e h.frame h.live h.pc
  have w : writes os.profile a.b (fieldAddr a.b 2112) 8 := .inl (g.connectionRead (by decide))
  have eq : (outputOp11 s).mem = s.mem.writeSize .q (fieldAddr a.b 2112)
      (BitVec.ofNat 64 (max (priorMax a.b (bytes a.initial.mem)) q.limits.maxData)) := by
    change s.mem.writeSize .q (s.regs.rbx+2112) s.regs.rax = _
    rw [h.conn,val,Nat.max_eq_right (Nat.le_of_lt inc)];rfl
  obtain ⟨ft,store⟩ := store_at e h.frame w eq
  refine ⟨_,.block path (txStoreScope e),⟨ft,h.live,?_,h.sp,h.conn,h.df,h.ambient,
    h.bankKeep e (written_record g (d := 2112) (by decide) store).1⟩,mem.store g store⟩
  change s.rip + 7 = _
  rw [h.pc,BitVec.add_assoc];rfl

def txLog (b : Buffers) (full : Bool) :=
  txLoadLog b ++ (if full then [] else txStoreLog b)

theorem transmit (e : Loaded l a) (c : Children Cpu) (h : CommitAt a s 1414)
    (mem : BeforeTx a.b (bytes a.initial.mem) (bytes s.mem) q) :
    ∃ t, Route engine os.profile a.b c
      ((txLog a.b (decide (q.limits.maxData ≤ priorMax a.b (bytes a.initial.mem)))).map Observation.step) s t ∧
      CommitAt a t 1437 ∧ Published a.b (bytes a.initial.mem) (bytes t.mem) q := by
  obtain ⟨u,r0,h0,eq,val⟩ := txLoad e c h mem
  have same : BeforeTx a.b (bytes a.initial.mem) (bytes u.mem) q := by rw [eq];exact mem
  by_cases le : q.limits.maxData ≤ priorMax a.b (bytes a.initial.mem)
  · rw [if_pos le] at h0
    refine ⟨u,?_,h0,same.keep e.geometry le⟩
    simpa [txLog,le] using r0
  · rw [if_neg le] at h0
    obtain ⟨t,r1,h1,done⟩ := txStore e c h0 same val (Nat.lt_of_not_ge le)
    refine ⟨t,?_,h1,done⟩
    simp only [txLog,decide_eq_true_eq,if_neg le,List.map_append]
    exact r0.append r1

end Quic.TPRead.X86_64
