import Proofs.QuicTPReadARM64Output

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



def txStoreLog (b : Buffers) : List Event := [⟨b.entry+1192,4,[(.write,fieldAddr b 2112,8)]⟩]

theorem txStore (e : Loaded l a) (c : Children Arm64.State)
    (h : CommitAt a s 1192) (mem : BeforeTx a.b (bytes a.initial.mem) (bytes s.mem) q)
    (val : reg s 9 = BitVec.ofNat 64 (max (priorMax a.b (bytes a.initial.mem)) q.limits.maxData)) :
    ∃ t, Route engine os.profile a.b c ((txStoreLog a.b).map Observation.step) s t ∧
      CommitAt a t 1196 ∧ Published a.b (bytes a.initial.mem) (bytes t.mem) q := by
  have g := e.geometry
  have w : writes os.profile a.b (fieldAddr a.b 2112) 8 := .inl (g.connectionRead (by decide))
  have addr : reg s 19+2112 = fieldAddr a.b 2112 := congrArg (· + 2112) h.conn
  have r := commitOpStep10 e h.frame h.live h.pc (by rw [addr];exact Framed.write e h.frame _ _ w)
  let t := commitOp10 s
  obtain ⟨ft,store⟩ := store_at (s := s) (t := t) (w := reg s 9) e h.frame w (by rw [← addr];rfl)
  have path : Path engine os.profile a.b (txStoreLog a.b) s t := by
    have log : [observe a.b.entry 298 s] = txStoreLog a.b := by
      change ([⟨a.b.entry+1192,4,[(.write,reg s 19+2112,8)]⟩] : List Event) = _
      rw [addr];rfl
    rw [← log];exact r
  have scope : Scoped os.profile a.b (txStoreLog a.b) :=
    .cons (g.observed (d := 1192) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,fieldAddr a.b 2112,8)) w)) .empty
  have pc : t.pc = a.b.entry+1196 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  rw [val] at store
  refine ⟨t,.block path scope,⟨ft,h.live,pc,h.sp,h.conn,h.ambient,?_⟩,mem.store g store⟩
  refine h.bank.keep ?_ g (written_record g (d := 2112) (by decide) store).1
  intro d v inside
  have eq := List.mem_map_of_mem (f := Prod.fst) inside
  simp [saved] at eq
  rw [show frame os.profile = 256 by cases os <;> rfl]
  omega

def txLog (b : Buffers) := txLoadLog b ++ chooseLog b ++ txStoreLog b

theorem transmit (e : Loaded l a) (c : Children Arm64.State)
    (h : CommitAt a s 1176) (mem : BeforeTx a.b (bytes a.initial.mem) (bytes s.mem) q) :
    ∃ t, Route engine os.profile a.b c ((txLog a.b).map Observation.step) s t ∧
      CommitAt a t 1196 ∧ Published a.b (bytes a.initial.mem) (bytes t.mem) q := by
  obtain ⟨u,r0,h0,m0,peer,old⟩ := txLoad e c h mem
  obtain ⟨w,r1,h1,m1,val⟩ := chooseLimit e c h0 mem.staged.words.2.2.1 (tx_bound _) peer old
  have same : BeforeTx a.b (bytes a.initial.mem) (bytes w.mem) q := by rw [m1,m0];exact mem
  obtain ⟨t,r2,h2,done⟩ := txStore e c h1 same val
  refine ⟨t,?_,h2,done⟩
  simp only [txLog,List.map_append]
  exact (r0.append r1).append r2

end Quic.TPRead.ARM64
