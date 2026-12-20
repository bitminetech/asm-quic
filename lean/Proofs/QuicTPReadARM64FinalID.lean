import Proofs.QuicTPReadARM64FinalRole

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

def sendTokenLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1156,4,[(.read,tokenBase p b,16)]⟩,⟨b.entry+1160,4,[(.write,fieldAddr b 144,16)]⟩]

theorem sendToken (e : Loaded l a) (c : Children Arm64.State) (h : PublishAt a s 1156 m q 9) :
    ∃ t, Route engine os.profile a.b c ((sendTokenLog os.profile a.b).map Observation.step) s t ∧
      CommitAt a t 1164 ∧
      ∃ mid, mid = written (bytes s.mem) (fieldAddr a.b 144) (wordAt (bytes s.mem) (tokenBase os.profile a.b)) ∧
        bytes t.mem = written mid (fieldAddr a.b 152) (wordAt (bytes s.mem) (tokenBase os.profile a.b+8)) := by
  have g := e.geometry
  have al : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact g.fp_aligned)
  have a0 : s.sp+232 = tokenBase os.profile a.b := by rw [h.sp];cases os <;> rfl
  have a1 : s.sp+232+8 = cell os.profile a.b 240 := by rw [h.sp,BitVec.add_assoc];rfl
  have r0 := commitOpStep1 e h.frame h.live h.pc al
    (by rw [a0];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
    (by rw [a1];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
  let u := commitOp1 s
  have pc : u.pc = a.b.entry + 1160 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have b0 : reg u 19+144 = fieldAddr a.b 144 := congrArg (· + 144) h.conn
  have b1 : reg u 19+144+8 = fieldAddr a.b 152 := by rw [b0,fieldAddr,BitVec.add_assoc];rfl
  have lo : reg u 9 = wordAt (bytes s.mem) (tokenBase os.profile a.b) := by
    change s.mem.read64 (s.sp+232) = _
    rw [a0,tokenBase,read_word _ _ (g.frameFit (d := stageOffset os.profile + 72) (by cases os <;> decide))]
  have hi : reg u 10 = wordAt (bytes s.mem) (tokenBase os.profile a.b+8) := by
    change s.mem.read64 (s.sp+232+8) = _
    rw [← a0,a1,read_word _ _ (g.frameFit (d := 240) (by cases os <;> decide))]
  have w0 : writes os.profile a.b (fieldAddr a.b 144) 8 := .inl (g.connectionRead (by decide))
  have w1 : writes os.profile a.b (fieldAddr a.b 152) 8 := .inl (g.connectionRead (by decide))
  have r1 := commitOpStep2 (s := u) e h.frame h.live pc
    (by rw [b0];exact Framed.write e h.frame _ _ w0)
    (by rw [b1];exact Framed.write e h.frame _ _ w1)
  let mid := {u with mem := u.mem.write64 (reg u 19+144) (reg u 9)}
  let t := commitOp2 u
  obtain ⟨fm,m0⟩ := store_at (s := u) (t := mid) (w := wordAt (bytes s.mem) (tokenBase os.profile a.b))
    e h.frame w0 (by rw [← b0,← lo])
  obtain ⟨ft,m1⟩ := store_at (s := mid) (t := t) (w := wordAt (bytes s.mem) (tokenBase os.profile a.b+8))
    e fm w1 (by rw [← b1,← hi];rfl)
  have log : [observe a.b.entry 289 s,observe a.b.entry 290 u] = sendTokenLog os.profile a.b := by
    change ([⟨a.b.entry+1156,4,[(.read,s.sp+232,16)]⟩,
      ⟨a.b.entry+1160,4,[(.write,reg u 19+144,16)]⟩] : List Event) = _
    rw [a0,b0];rfl
  have path : Path engine os.profile a.b (sendTokenLog os.profile a.b) s t := by
    rw [← log];exact r0.append r1
  have scope : Scoped os.profile a.b (sendTokenLog os.profile a.b) :=
    .cons (g.observed (d := 1156) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,tokenBase os.profile a.b,16))
        (show reads os.profile a.b _ _ from .inr (.inr (g.frameRead (by cases os <;> decide) (by decide))))))
    (.cons (g.observed (d := 1160) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,fieldAddr a.b 144,16))
        (show writes os.profile a.b _ _ from .inl (Quic.HeapAlloc.Registered.inside_offset g.record
          (d := 144) (by change 144+16 ≤ 2120;decide) (by decide))))) .empty)
  have pc' : t.pc = a.b.entry + 1164 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  refine ⟨t,.block path scope,⟨ft,h.live,pc',h.sp,h.conn,h.ambient,?_⟩,_,m0,m1⟩
  refine (h.commitAt e).bank.keep ?_ g ?_
  · intro d v mem
    have eq := List.mem_map_of_mem (f := Prod.fst) mem
    simp [saved] at eq
    rw [show frame os.profile = 256 by cases os <;> rfl]
    omega
  · intro x hit
    exact ((written_record g (d := 152) (by decide) m1).1 x hit).trans
      ((written_record g (d := 144) (by decide) m0).1 x hit)

end Quic.TPRead.ARM64
