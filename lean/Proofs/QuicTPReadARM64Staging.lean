import Proofs.QuicTPReadARM64CopyEnd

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


theorem publishPair0 (e : Loaded l a) (c : Children Arm64.State)
    (h : PublishAt a s 1112 m q 0) :
    ∃ t, Route engine os.profile a.b c ((pairLog os.profile a.b 0).map Observation.step) s t ∧
      PublishAt a t 1120 m q 2 := by
  have g := e.geometry
  have stage : stageOffset os.profile = 160 := by cases os <;> rfl
  have al : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact g.fp_aligned)
  have a0 : s.sp+160 = cell os.profile a.b 160 := by rw [h.sp];rfl
  have a1 : s.sp+160+8 = cell os.profile a.b 168 := by rw [h.sp,BitVec.add_assoc];rfl
  have r0 := publishOpStep1 e h.frame h.live h.pc al
    (by rw [a0];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
    (by rw [a1];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
  let u := publishOp1 s
  have pc : u.pc = a.b.entry + 1116 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have base : reg u 11 = a.b.connection + 2040 := h.base
  have b0 : reg u 11+0 = fieldAddr a.b 2040 := by rw [base,BitVec.add_assoc];rfl
  have b1 : reg u 11+0+8 = fieldAddr a.b 2048 := by rw [b0,fieldAddr,BitVec.add_assoc];rfl
  have lo : reg u 9 = BitVec.ofNat 64 (limitAt q.limits 0) := by
    change s.mem.read64 (s.sp+160) = _
    rw [a0,read_word _ _ (g.frameFit (d := 160) (by cases os <;> decide))]
    have value := h.mem.load g (k := 0) (by decide)
    rw [stage] at value
    exact value
  have hi : reg u 10 = BitVec.ofNat 64 (limitAt q.limits 1) := by
    change s.mem.read64 (s.sp+160+8) = _
    rw [a1,read_word _ _ (g.frameFit (d := 168) (by cases os <;> decide))]
    have value := h.mem.load g (k := 1) (by decide)
    rw [stage] at value
    exact value
  have w0 : writes os.profile a.b (fieldAddr a.b 2040) 8 := .inl (g.connectionRead (by decide))
  have w1 : writes os.profile a.b (fieldAddr a.b 2048) 8 := .inl (g.connectionRead (by decide))
  have r1 := publishOpStep2 (s := u) e h.frame h.live pc
    (by rw [b0];exact Framed.write e h.frame _ _ w0)
    (by rw [b1];exact Framed.write e h.frame _ _ w1)
  let mid := {u with mem := u.mem.write64 (reg u 11+0) (reg u 9)}
  let t := publishOp2 u
  obtain ⟨fm,m0⟩ := store_at (s := u) (t := mid) (w := BitVec.ofNat 64 (limitAt q.limits 0))
    e h.frame w0 (by rw [← b0,← lo])
  obtain ⟨ft,m1⟩ := store_at (s := mid) (t := t) (w := BitVec.ofNat 64 (limitAt q.limits 1))
    e fm w1 (by rw [← b1,← hi];rfl)
  have log : [observe a.b.entry 278 s,observe a.b.entry 279 u] = pairLog os.profile a.b 0 := by
    change ([⟨a.b.entry+1112,4,[(.read,s.sp+160,16)]⟩,
      ⟨a.b.entry+1116,4,[(.write,reg u 11,16)]⟩] : List Event) = _
    rw [a0,base];rfl
  have path : Path engine os.profile a.b (pairLog os.profile a.b 0) s t := by
    rw [← log];exact r0.append r1
  have pc' : t.pc = a.b.entry + 1120 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  exact ⟨t,.block path (pairScope e (by decide)),ft,h.live,pc',h.sp,h.conn,h.seen,h.ambient,
    base,(h.mem.next g (by decide) m0).next g (by decide) m1⟩


theorem publishPair2 (e : Loaded l a) (c : Children Arm64.State)
    (h : PublishAt a s 1120 m q 2) :
    ∃ t, Route engine os.profile a.b c ((pairLog os.profile a.b 2).map Observation.step) s t ∧
      PublishAt a t 1128 m q 4 := by
  have g := e.geometry
  have stage : stageOffset os.profile = 160 := by cases os <;> rfl
  have al : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact g.fp_aligned)
  have a0 : s.sp+176 = cell os.profile a.b 176 := by rw [h.sp];rfl
  have a1 : s.sp+176+8 = cell os.profile a.b 184 := by rw [h.sp,BitVec.add_assoc];rfl
  have r0 := publishOpStep3 e h.frame h.live h.pc al
    (by rw [a0];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
    (by rw [a1];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
  let u := publishOp3 s
  have pc : u.pc = a.b.entry + 1124 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have base : reg u 11 = a.b.connection + 2040 := h.base
  have b0 : reg u 11+16 = fieldAddr a.b 2056 := by rw [base,BitVec.add_assoc];rfl
  have b1 : reg u 11+16+8 = fieldAddr a.b 2064 := by rw [b0,fieldAddr,BitVec.add_assoc];rfl
  have lo : reg u 9 = BitVec.ofNat 64 (limitAt q.limits 2) := by
    change s.mem.read64 (s.sp+176) = _
    rw [a0,read_word _ _ (g.frameFit (d := 176) (by cases os <;> decide))]
    have value := h.mem.load g (k := 2) (by decide)
    rw [stage] at value
    exact value
  have hi : reg u 10 = BitVec.ofNat 64 (limitAt q.limits 3) := by
    change s.mem.read64 (s.sp+176+8) = _
    rw [a1,read_word _ _ (g.frameFit (d := 184) (by cases os <;> decide))]
    have value := h.mem.load g (k := 3) (by decide)
    rw [stage] at value
    exact value
  have w0 : writes os.profile a.b (fieldAddr a.b 2056) 8 := .inl (g.connectionRead (by decide))
  have w1 : writes os.profile a.b (fieldAddr a.b 2064) 8 := .inl (g.connectionRead (by decide))
  have r1 := publishOpStep4 (s := u) e h.frame h.live pc
    (by rw [b0];exact Framed.write e h.frame _ _ w0)
    (by rw [b1];exact Framed.write e h.frame _ _ w1)
  let mid := {u with mem := u.mem.write64 (reg u 11+16) (reg u 9)}
  let t := publishOp4 u
  obtain ⟨fm,m0⟩ := store_at (s := u) (t := mid) (w := BitVec.ofNat 64 (limitAt q.limits 2))
    e h.frame w0 (by rw [← b0,← lo])
  obtain ⟨ft,m1⟩ := store_at (s := mid) (t := t) (w := BitVec.ofNat 64 (limitAt q.limits 3))
    e fm w1 (by rw [← b1,← hi];rfl)
  have log : [observe a.b.entry 280 s,observe a.b.entry 281 u] = pairLog os.profile a.b 2 := by
    change ([⟨a.b.entry+1120,4,[(.read,s.sp+176,16)]⟩,
      ⟨a.b.entry+1124,4,[(.write,reg u 11+16,16)]⟩] : List Event) = _
    rw [a0,b0];rfl
  have path : Path engine os.profile a.b (pairLog os.profile a.b 2) s t := by
    rw [← log];exact r0.append r1
  have pc' : t.pc = a.b.entry + 1128 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  exact ⟨t,.block path (pairScope e (by decide)),ft,h.live,pc',h.sp,h.conn,h.seen,h.ambient,
    base,(h.mem.next g (by decide) m0).next g (by decide) m1⟩


theorem publishPair4 (e : Loaded l a) (c : Children Arm64.State)
    (h : PublishAt a s 1128 m q 4) :
    ∃ t, Route engine os.profile a.b c ((pairLog os.profile a.b 4).map Observation.step) s t ∧
      PublishAt a t 1136 m q 6 := by
  have g := e.geometry
  have stage : stageOffset os.profile = 160 := by cases os <;> rfl
  have al : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact g.fp_aligned)
  have a0 : s.sp+192 = cell os.profile a.b 192 := by rw [h.sp];rfl
  have a1 : s.sp+192+8 = cell os.profile a.b 200 := by rw [h.sp,BitVec.add_assoc];rfl
  have r0 := publishOpStep5 e h.frame h.live h.pc al
    (by rw [a0];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
    (by rw [a1];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
  let u := publishOp5 s
  have pc : u.pc = a.b.entry + 1132 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have base : reg u 11 = a.b.connection + 2040 := h.base
  have b0 : reg u 11+32 = fieldAddr a.b 2072 := by rw [base,BitVec.add_assoc];rfl
  have b1 : reg u 11+32+8 = fieldAddr a.b 2080 := by rw [b0,fieldAddr,BitVec.add_assoc];rfl
  have lo : reg u 9 = BitVec.ofNat 64 (limitAt q.limits 4) := by
    change s.mem.read64 (s.sp+192) = _
    rw [a0,read_word _ _ (g.frameFit (d := 192) (by cases os <;> decide))]
    have value := h.mem.load g (k := 4) (by decide)
    rw [stage] at value
    exact value
  have hi : reg u 10 = BitVec.ofNat 64 (limitAt q.limits 5) := by
    change s.mem.read64 (s.sp+192+8) = _
    rw [a1,read_word _ _ (g.frameFit (d := 200) (by cases os <;> decide))]
    have value := h.mem.load g (k := 5) (by decide)
    rw [stage] at value
    exact value
  have w0 : writes os.profile a.b (fieldAddr a.b 2072) 8 := .inl (g.connectionRead (by decide))
  have w1 : writes os.profile a.b (fieldAddr a.b 2080) 8 := .inl (g.connectionRead (by decide))
  have r1 := publishOpStep6 (s := u) e h.frame h.live pc
    (by rw [b0];exact Framed.write e h.frame _ _ w0)
    (by rw [b1];exact Framed.write e h.frame _ _ w1)
  let mid := {u with mem := u.mem.write64 (reg u 11+32) (reg u 9)}
  let t := publishOp6 u
  obtain ⟨fm,m0⟩ := store_at (s := u) (t := mid) (w := BitVec.ofNat 64 (limitAt q.limits 4))
    e h.frame w0 (by rw [← b0,← lo])
  obtain ⟨ft,m1⟩ := store_at (s := mid) (t := t) (w := BitVec.ofNat 64 (limitAt q.limits 5))
    e fm w1 (by rw [← b1,← hi];rfl)
  have log : [observe a.b.entry 282 s,observe a.b.entry 283 u] = pairLog os.profile a.b 4 := by
    change ([⟨a.b.entry+1128,4,[(.read,s.sp+192,16)]⟩,
      ⟨a.b.entry+1132,4,[(.write,reg u 11+32,16)]⟩] : List Event) = _
    rw [a0,b0];rfl
  have path : Path engine os.profile a.b (pairLog os.profile a.b 4) s t := by
    rw [← log];exact r0.append r1
  have pc' : t.pc = a.b.entry + 1136 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  exact ⟨t,.block path (pairScope e (by decide)),ft,h.live,pc',h.sp,h.conn,h.seen,h.ambient,
    base,(h.mem.next g (by decide) m0).next g (by decide) m1⟩


theorem publishPair6 (e : Loaded l a) (c : Children Arm64.State)
    (h : PublishAt a s 1136 m q 6) :
    ∃ t, Route engine os.profile a.b c ((pairLog os.profile a.b 6).map Observation.step) s t ∧
      PublishAt a t 1144 m q 8 := by
  have g := e.geometry
  have stage : stageOffset os.profile = 160 := by cases os <;> rfl
  have al : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact g.fp_aligned)
  have a0 : s.sp+208 = cell os.profile a.b 208 := by rw [h.sp];rfl
  have a1 : s.sp+208+8 = cell os.profile a.b 216 := by rw [h.sp,BitVec.add_assoc];rfl
  have r0 := publishOpStep7 e h.frame h.live h.pc al
    (by rw [a0];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
    (by rw [a1];exact Framed.read e h.frame _ _ (.inr (.inr (g.frameRead (by cases os <;> decide) (by decide)))))
  let u := publishOp7 s
  have pc : u.pc = a.b.entry + 1140 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have base : reg u 11 = a.b.connection + 2040 := h.base
  have b0 : reg u 11+48 = fieldAddr a.b 2088 := by rw [base,BitVec.add_assoc];rfl
  have b1 : reg u 11+48+8 = fieldAddr a.b 2096 := by rw [b0,fieldAddr,BitVec.add_assoc];rfl
  have lo : reg u 9 = BitVec.ofNat 64 (limitAt q.limits 6) := by
    change s.mem.read64 (s.sp+208) = _
    rw [a0,read_word _ _ (g.frameFit (d := 208) (by cases os <;> decide))]
    have value := h.mem.load g (k := 6) (by decide)
    rw [stage] at value
    exact value
  have hi : reg u 10 = BitVec.ofNat 64 (limitAt q.limits 7) := by
    change s.mem.read64 (s.sp+208+8) = _
    rw [a1,read_word _ _ (g.frameFit (d := 216) (by cases os <;> decide))]
    have value := h.mem.load g (k := 7) (by decide)
    rw [stage] at value
    exact value
  have w0 : writes os.profile a.b (fieldAddr a.b 2088) 8 := .inl (g.connectionRead (by decide))
  have w1 : writes os.profile a.b (fieldAddr a.b 2096) 8 := .inl (g.connectionRead (by decide))
  have r1 := publishOpStep8 (s := u) e h.frame h.live pc
    (by rw [b0];exact Framed.write e h.frame _ _ w0)
    (by rw [b1];exact Framed.write e h.frame _ _ w1)
  let mid := {u with mem := u.mem.write64 (reg u 11+48) (reg u 9)}
  let t := publishOp8 u
  obtain ⟨fm,m0⟩ := store_at (s := u) (t := mid) (w := BitVec.ofNat 64 (limitAt q.limits 6))
    e h.frame w0 (by rw [← b0,← lo])
  obtain ⟨ft,m1⟩ := store_at (s := mid) (t := t) (w := BitVec.ofNat 64 (limitAt q.limits 7))
    e fm w1 (by rw [← b1,← hi];rfl)
  have log : [observe a.b.entry 284 s,observe a.b.entry 285 u] = pairLog os.profile a.b 6 := by
    change ([⟨a.b.entry+1136,4,[(.read,s.sp+208,16)]⟩,
      ⟨a.b.entry+1140,4,[(.write,reg u 11+48,16)]⟩] : List Event) = _
    rw [a0,b0];rfl
  have path : Path engine os.profile a.b (pairLog os.profile a.b 6) s t := by
    rw [← log];exact r0.append r1
  have pc' : t.pc = a.b.entry + 1144 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  exact ⟨t,.block path (pairScope e (by decide)),ft,h.live,pc',h.sp,h.conn,h.seen,h.ambient,
    base,(h.mem.next g (by decide) m0).next g (by decide) m1⟩

end Quic.TPRead.ARM64
