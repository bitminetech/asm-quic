import Proofs.QuicTPReadARM64Staging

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


def lastLimitLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1144,4,[(.read,cell p b 224,8)]⟩,⟨b.entry+1148,4,[(.write,fieldAddr b 2104,8)]⟩]

theorem lastLimit (e : Loaded l a) (c : Children Arm64.State)
    (h : PublishAt a s 1144 m q 8) :
    ∃ t, Route engine os.profile a.b c ((lastLimitLog os.profile a.b).map Observation.step) s t ∧
      PublishAt a t 1152 m q 9 := by
  have g := e.geometry
  have stage : stageOffset os.profile = 160 := by cases os <;> rfl
  have al : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact g.fp_aligned)
  have a0 : s.sp+224 = cell os.profile a.b 224 := by rw [h.sp];rfl
  have read : reads os.profile a.b (cell os.profile a.b 224) 8 :=
    .inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))
  have write : writes os.profile a.b (fieldAddr a.b 2104) 8 := .inl (g.connectionRead (by decide))
  have r0 := publishOpStep9 e h.frame h.live h.pc al (by rw [a0];exact Framed.read e h.frame _ _ read)
  let u := publishOp9 s
  have pc : u.pc = a.b.entry + 1148 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have addr : reg u 19+2104 = fieldAddr a.b 2104 := congrArg (· + 2104) h.conn
  have val : reg u 9 = BitVec.ofNat 64 (limitAt q.limits 8) := by
    change s.mem.read64 (s.sp+224) = _
    rw [a0,read_word _ _ (g.frameFit (d := 224) (by cases os <;> decide))]
    have value := h.mem.load g (k := 8) (by decide)
    rw [stage] at value
    exact value
  have r1 := publishOpStep10 (s := u) e h.frame h.live pc (by rw [addr];exact Framed.write e h.frame _ _ write)
  let t := publishOp10 u
  obtain ⟨ft,store⟩ := store_at (s := u) (t := t) (w := BitVec.ofNat 64 (limitAt q.limits 8))
    e h.frame write (by rw [← addr,← val];rfl)
  have log : [observe a.b.entry 286 s,observe a.b.entry 287 u] = lastLimitLog os.profile a.b := by
    change ([⟨a.b.entry+1144,4,[(.read,s.sp+224,8)]⟩,
      ⟨a.b.entry+1148,4,[(.write,reg u 19+2104,8)]⟩] : List Event) = _
    rw [a0,addr];rfl
  have path : Path engine os.profile a.b (lastLimitLog os.profile a.b) s t := by
    rw [← log];exact r0.append r1
  have scope : Scoped os.profile a.b (lastLimitLog os.profile a.b) :=
    .cons (g.observed (d := 1144) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,cell os.profile a.b 224,8)) read))
      (.cons (g.observed (d := 1148) (by rw [size os];decide) (by decide)
        (singleAccess (x := (.write,fieldAddr a.b 2104,8)) write)) .empty)
  have pc' : t.pc = a.b.entry + 1152 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  exact ⟨t,.block path scope,ft,h.live,pc',h.sp,h.conn,h.seen,h.ambient,h.base,h.mem.next g (by decide) store⟩

def publishLog (p : Profile) (b : Buffers) :=
  addressLog b ++ pairLog p b 0 ++ pairLog p b 2 ++ pairLog p b 4 ++ pairLog p b 6 ++ lastLimitLog p b

theorem publishLimits (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1108 a.b.stop [] q) :
    ∃ t, Route engine os.profile a.b c ((publishLog os.profile a.b).map Observation.step) s t ∧
      PublishAt a t 1152 (bytes s.mem) q 9 := by
  obtain ⟨_,r0,h0⟩ := beginPublication e c h
  obtain ⟨_,r1,h1⟩ := publishPair0 e c h0
  obtain ⟨_,r2,h2⟩ := publishPair2 e c h1
  obtain ⟨_,r3,h3⟩ := publishPair4 e c h2
  obtain ⟨_,r4,h4⟩ := publishPair6 e c h3
  obtain ⟨t,r5,h5⟩ := lastLimit e c h4
  refine ⟨t,?_,h5⟩
  simp only [publishLog,List.map_append]
  exact ((((r0.append r1).append r2).append r3).append r4).append r5

end Quic.TPRead.ARM64
