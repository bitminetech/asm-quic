import Proofs.QuicTPReadARM64FinalID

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


open Quic.StreamFree.Registered (written)

def flagLog (b : Buffers) : List Event :=
  [⟨b.entry+1164,4,[(.read,fieldAddr b 72,8)]⟩,⟨b.entry+1168,4,[]⟩,
    ⟨b.entry+1172,4,[(.write,fieldAddr b 72,8)]⟩]

theorem setFlag (e : Loaded l a) (c : Children Arm64.State) (h : CommitAt a s 1164) :
    ∃ t, Route engine os.profile a.b c ((flagLog a.b).map Observation.step) s t ∧
      CommitAt a t 1176 ∧ bytes t.mem = written (bytes s.mem) (fieldAddr a.b 72)
        (wordAt (bytes s.mem) (fieldAddr a.b 72) ||| 65536) := by
  have g := e.geometry
  have read : reads os.profile a.b (fieldAddr a.b 72) 8 := .inl (g.connectionRead (by decide))
  have write : writes os.profile a.b (fieldAddr a.b 72) 8 := .inl (g.connectionRead (by decide))
  have a0 : reg s 19 + 72 = fieldAddr a.b 72 := congrArg (· + 72) h.conn
  have r0 := commitOpStep3 e h.frame h.live h.pc (by rw [a0];exact Framed.read e h.frame _ _ read)
  let u := commitOp3 s
  have p1 : u.pc = a.b.entry + 1168 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := commitOpStep4 (s := u) e h.frame h.live p1
  let w := commitOp4 u
  have p2 : w.pc = a.b.entry + 1172 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have a1 : reg w 19+72 = fieldAddr a.b 72 := a0
  have val : reg w 9 = wordAt (bytes s.mem) (fieldAddr a.b 72) ||| 65536 := by
    change s.mem.read64 (reg s 19+72) ||| 65536 = _
    rw [a0,fieldAddr,read_word _ _ (g.connectionFit (d := 72) (by decide))]
  have r2 := commitOpStep5 (s := w) e h.frame h.live p2 (by rw [a1];exact Framed.write e h.frame _ _ write)
  let t := commitOp5 w
  obtain ⟨ft,store⟩ := store_at (s := w) (t := t) (w := wordAt (bytes s.mem) (fieldAddr a.b 72) ||| 65536)
    e h.frame write (by rw [← val,← a1];rfl)
  have log : [observe a.b.entry 291 s,observe a.b.entry 292 u,observe a.b.entry 293 w] = flagLog a.b := by
    change ([⟨a.b.entry+1164,4,[(.read,reg s 19+72,8)]⟩,⟨a.b.entry+1168,4,[]⟩,
      ⟨a.b.entry+1172,4,[(.write,reg w 19+72,8)]⟩] : List Event) = _
    rw [a0,a1];rfl
  have path : Path engine os.profile a.b (flagLog a.b) s t := by
    rw [← log];exact (r0.append r1).append r2
  have scope : Scoped os.profile a.b (flagLog a.b) :=
    .cons (g.observed (d := 1164) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,fieldAddr a.b 72,8)) read))
      (.cons (g.observed (d := 1168) (by rw [size os];decide) (by decide) noAccess)
        (.cons (g.observed (d := 1172) (by rw [size os];decide) (by decide)
          (singleAccess (x := (.write,fieldAddr a.b 72,8)) write)) .empty))
  have pc : t.pc = a.b.entry + 1176 := by
    change w.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨t,.block path scope,⟨ft,h.live,pc,h.sp,h.conn,h.ambient,?_⟩,store⟩
  refine h.bank.keep ?_ g (written_record g (d := 72) (by decide) store).1
  intro d v mem
  have eq := List.mem_map_of_mem (f := Prod.fst) mem
  simp [saved] at eq
  rw [show frame os.profile = 256 by cases os <;> rfl]
  omega

end Quic.TPRead.ARM64
