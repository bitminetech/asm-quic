import Proofs.QuicExpandLabelARM64Bytes

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

def formatLog (base : Address) (s : State) : List Event :=
  [⟨base+112,4,[]⟩,
   ⟨base+116,4,[]⟩,
   ⟨base+120,4,[(.write,spot s 912,1)]⟩,
   ⟨base+124,4,[(.write,spot s 913,1)]⟩,
   ⟨base+128,4,[]⟩,
   ⟨base+132,4,[(.write,spot s 914,1)]⟩,
   ⟨base+136,4,[]⟩,
   ⟨base+140,4,[]⟩,
   ⟨base+144,4,[]⟩,
   ⟨base+148,4,[]⟩,
   ⟨base+152,4,[(.write,spot s 915,8)]⟩,
   ⟨base+156,4,[]⟩,
   ⟨base+160,4,[]⟩,
   ⟨base+164,4,[]⟩]

theorem formatPath (e : Entry os base s) (h : At base s t 112) (f28 : Local s t.mem)
    (args : ArgsSaved s t) (keyBytes : Secret s t.mem) :
    ∃ u, Path (win os) base t (formatLog base s) u ∧ At base s u 168 ∧
      Local s u.mem ∧ ArgsSaved s u ∧ Secret s u.mem ∧
      collect u.mem.read8 (spot s 912) 9 = tlsPrefix s ∧ reg u 26 = spot s 912 ∧
      reg u 0 = spot s 921 ∧ reg u 1 = reg s 1 ∧ reg u 2 = reg s 2 := by
  let z28 := t
  have pc28 : z28.pc = base+112 := h.pc
  have p28 := one (s:=z28) (k:=28) (f28.code e) (by decide) pc28 h.live (dec28 (win os))
    (op28_eq _ _)
  let z29 := op28 z28
  have pc29 : z29.pc = base+116 := by
    change z28.pc+4 = _
    rw [pc28,BitVec.add_assoc];rfl
  have p29 := one (s:=z29) (k:=29) (f28.code e) (by decide) pc29 h.live (dec29 (win os))
    (op29_eq _ _)
  let z30 := op29 z29
  have pc30 : z30.pc = base+120 := by
    change z29.pc+4 = _
    rw [pc29,BitVec.add_assoc];rfl
  have a30 : reg z30 26 = spot s 912 := by
    change t.sp+80 = _
    rw [h.sp];exact workAdd s 80
  have w30 : z30.mem.canWrite (reg z30 26) 1 = true := by
    rw [a30];exact f28.permit e (by decide)
  have p30 := one (s:=z30) (k:=30) (f28.code e) (by decide) pc30 h.live (dec30 (win os))
    (op30_eq _ _ w30)
  change Path (win os) base z30 [⟨base+120,4,[(.write,reg z30 26,1)]⟩] _ at p30
  rw [a30] at p30
  let z31 := op30 z30
  have pc31 : z31.pc = base+124 := by
    change z30.pc+4 = _
    rw [pc30,BitVec.add_assoc];rfl
  have mem31 : z31.mem = z28.mem.write8 (spot s 912) ((reg s 5 >>> 8).setWidth 8) := by
    rw [← a30,← args.length];rfl
  have d31 : Changed s 912 1 z28.mem z31.mem := by
    rw [mem31];exact storedByte _ _ _ _
  have f31 := f28.next e d31 (by decide) (by decide) (by decide)
  have a31 : reg z31 26+1 = spot s 913 := by
    change t.sp+80+1 = _
    rw [h.sp,BitVec.add_assoc];exact workAdd s 81
  have w31 : z31.mem.canWrite (reg z31 26+1) 1 = true := by
    rw [a31];exact f31.permit e (by decide)
  have p31 := one (s:=z31) (k:=31) (f31.code e) (by decide) pc31 h.live (dec31 (win os))
    (op31_eq _ _ w31)
  change Path (win os) base z31 [⟨base+124,4,[(.write,reg z31 26+1,1)]⟩] _ at p31
  rw [a31] at p31
  let z32 := op31 z31
  have pc32 : z32.pc = base+128 := by
    change z31.pc+4 = _
    rw [pc31,BitVec.add_assoc];rfl
  have mem32 : z32.mem = z31.mem.write8 (spot s 913) ((reg s 5).setWidth 8) := by
    rw [← a31,← args.length];rfl
  have d32 : Changed s 913 1 z31.mem z32.mem := by
    rw [mem32];exact storedByte _ _ _ _
  have f32 := f31.next e d32 (by decide) (by decide) (by decide)
  have p32 := one (s:=z32) (k:=32) (f32.code e) (by decide) pc32 h.live (dec32 (win os))
    (op32_eq _ _)
  let z33 := op32 z32
  have pc33 : z33.pc = base+132 := by
    change z32.pc+4 = _
    rw [pc32,BitVec.add_assoc];rfl
  have a33 : reg z33 26+2 = spot s 914 := by
    change t.sp+80+2 = _
    rw [h.sp,BitVec.add_assoc];exact workAdd s 82
  have w33 : z33.mem.canWrite (reg z33 26+2) 1 = true := by
    rw [a33];exact f32.permit e (by decide)
  have p33 := one (s:=z33) (k:=33) (f32.code e) (by decide) pc33 h.live (dec33 (win os))
    (op33_eq _ _ w33)
  change Path (win os) base z33 [⟨base+132,4,[(.write,reg z33 26+2,1)]⟩] _ at p33
  rw [a33] at p33
  let z34 := op33 z33
  have pc34 : z34.pc = base+136 := by
    change z33.pc+4 = _
    rw [pc33,BitVec.add_assoc];rfl
  have mem34 : z34.mem = z32.mem.write8 (spot s 914) ((reg s 2+6).setWidth 8) := by
    rw [← a33,← args.labelLen];rfl
  have d34 : Changed s 914 1 z32.mem z34.mem := by
    rw [mem34];exact storedByte _ _ _ _
  have f34 := f32.next e d34 (by decide) (by decide) (by decide)
  have p34 := one (s:=z34) (k:=34) (f34.code e) (by decide) pc34 h.live (dec34 (win os))
    (op34_eq _ _)
  let z35 := op34 z34
  have pc35 : z35.pc = base+140 := by
    change z34.pc+4 = _
    rw [pc34,BitVec.add_assoc];rfl
  have p35 := one (s:=z35) (k:=35) (f34.code e) (by decide) pc35 h.live (dec35 (win os))
    (op35_eq _ _)
  let z36 := op35 z35
  have pc36 : z36.pc = base+144 := by
    change z35.pc+4 = _
    rw [pc35,BitVec.add_assoc];rfl
  have p36 := one (s:=z36) (k:=36) (f34.code e) (by decide) pc36 h.live (dec36 (win os))
    (op36_eq _ _)
  let z37 := op36 z36
  have pc37 : z37.pc = base+148 := by
    change z36.pc+4 = _
    rw [pc36,BitVec.add_assoc];rfl
  have p37 := one (s:=z37) (k:=37) (f34.code e) (by decide) pc37 h.live (dec37 (win os))
    (op37_eq _ _)
  let z38 := op37 z37
  have pc38 : z38.pc = base+152 := by
    change z37.pc+4 = _
    rw [pc37,BitVec.add_assoc];rfl
  have a38 : reg z38 26+3 = spot s 915 := by
    change t.sp+80+3 = _
    rw [h.sp,BitVec.add_assoc];exact workAdd s 83
  have w38 : z38.mem.canWrite (reg z38 26+3) 8 = true := by
    rw [a38];exact f34.permit e (by decide)
  have p38 := one (s:=z38) (k:=38) (f34.code e) (by decide) pc38 h.live (dec38 (win os))
    (op38_eq _ _ w38)
  change Path (win os) base z38 [⟨base+152,4,[(.write,reg z38 26+3,8)]⟩] _ at p38
  rw [a38] at p38
  let z39 := op38 z38
  have pc39 : z39.pc = base+156 := by
    change z38.pc+4 = _
    rw [pc38,BitVec.add_assoc];rfl
  have mem39 : z39.mem = z34.mem.write64 (spot s 915) 0x203331736c74#64 := by
    have imm : reg z38 9 = 0x203331736c74#64 := prefixValue z34
    change z34.mem.write64 (reg z38 26+3) ((reg z38 9).setWidth 64) = _
    rw [a38,imm];rfl
  have d39 : Changed s 915 8 z34.mem z39.mem := by
    rw [mem39];exact stored e _ _ (by decide)
  have f39 := f34.next e d39 (by decide) (by decide) (by decide)
  have p39 := one (s:=z39) (k:=39) (f39.code e) (by decide) pc39 h.live (dec39 (win os))
    (op39_eq _ _)
  let z40 := op39 z39
  have pc40 : z40.pc = base+160 := by
    change z39.pc+4 = _
    rw [pc39,BitVec.add_assoc];rfl
  have p40 := one (s:=z40) (k:=40) (f39.code e) (by decide) pc40 h.live (dec40 (win os))
    (op40_eq _ _)
  let z41 := op40 z40
  have pc41 : z41.pc = base+164 := by
    change z40.pc+4 = _
    rw [pc40,BitVec.add_assoc];rfl
  have p41 := one (s:=z41) (k:=41) (f39.code e) (by decide) pc41 h.live (dec41 (win os))
    (op41_eq _ _)
  let z42 := op41 z41
  have pc42 : z42.pc = base+168 := by
    change z41.pc+4 = _
    rw [pc41,BitVec.add_assoc];rfl
  have kept : Same s t.mem z39.mem 832 56 :=
    (((d31.same e (by decide) (by decide) (by decide)).trans
      (d32.same e (by decide) (by decide) (by decide))).trans
      (d34.same e (by decide) (by decide) (by decide))).trans
      (d39.same e (by decide) (by decide) (by decide))
  refine ⟨z42,p28.trans (p29.trans (p30.trans (p31.trans (p32.trans (p33.trans (p34.trans (p35.trans (p36.trans (p37.trans (p38.trans (p39.trans (p40.trans (p41))))))))))))),⟨pc42,h.live,h.sp,f39.stable⟩,f39,
    ⟨args.secret,args.label,args.labelLen,args.context,args.contextLen,args.length,args.dst⟩,
    keyBytes.keep e kept,?_,a30,?_,args.label,args.labelLen⟩
  · change collect z39.mem.read8 _ _ = _
    rw [mem39,mem34,mem32,mem31]
    exact prefixBytes e t.mem
  · change t.sp+80+9 = _
    rw [h.sp,BitVec.add_assoc];exact workAdd s 89

end Quic.ExpandLabel.ARM64
