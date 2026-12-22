import Proofs.QuicInitialDeriveARM64Issued

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}

def clientExpandLog (base : Address) : List Event :=
  [⟨base+340,4,[]⟩,⟨base+344,4,[]⟩,⟨base+348,4,[]⟩,⟨base+352,4,[]⟩,
   ⟨base+356,4,[]⟩,⟨base+360,4,[]⟩,⟨base+364,4,[]⟩,⟨base+368,4,[]⟩]

theorem clientExpand (e : Entry os base s)
    (h : Phase base s t 340 done) :
    ∃ u, Path (win os) base t (clientExpandLog base) u ∧ ForExpand base s u .client 372 done := by
  have code := h.stable.code e
  let z85 := t
  have pc85 : z85.pc = base+340 := h.pc
  have p85 := one (s:=z85) (k:=85) code (by decide) pc85 h.live (dec85 (win os)) (op85_eq _ z85)
  let z86 := op85 z85
  have pc86 : z86.pc = base+344 := by
    change z85.pc+4 = _
    rw [pc85,BitVec.add_assoc];rfl
  have p86 := one (s:=z86) (k:=86) code (by decide) pc86 h.live (dec86 (win os)) (op86_eq _ z86)
  let z87 := op86 z86
  have pc87 : z87.pc = base+348 := by
    change z86.pc+4 = _
    rw [pc86,BitVec.add_assoc];rfl
  have p87 := one (s:=z87) (k:=87) code (by decide) pc87 h.live (dec87 (win os)) (op87_eq _ z87)
  let z88 := op87 z87
  have pc88 : z88.pc = base+352 := by
    change z87.pc+4 = _
    rw [pc87,BitVec.add_assoc];rfl
  have p88 := one (s:=z88) (k:=88) code (by decide) pc88 h.live (dec88 (win os)) (op88_eq _ z88)
  let z89 := op88 z88
  have pc89 : z89.pc = base+356 := by
    change z88.pc+4 = _
    rw [pc88,BitVec.add_assoc];rfl
  have p89 := one (s:=z89) (k:=89) code (by decide) pc89 h.live (dec89 (win os)) (op89_eq _ z89)
  let z90 := op89 z89
  have pc90 : z90.pc = base+360 := by
    change z89.pc+4 = _
    rw [pc89,BitVec.add_assoc];rfl
  have p90 := one (s:=z90) (k:=90) code (by decide) pc90 h.live (dec90 (win os)) (op90_eq _ z90)
  let z91 := op90 z90
  have pc91 : z91.pc = base+364 := by
    change z90.pc+4 = _
    rw [pc90,BitVec.add_assoc];rfl
  have p91 := one (s:=z91) (k:=91) code (by decide) pc91 h.live (dec91 (win os)) (op91_eq _ z91)
  let z92 := op91 z91
  have pc92 : z92.pc = base+368 := by
    change z91.pc+4 = _
    rw [pc91,BitVec.add_assoc];rfl
  have p92 := one (s:=z92) (k:=92) code (by decide) pc92 h.live (dec92 (win os)) (op92_eq _ z92)
  refine ⟨_,p85.trans (p86.trans (p87.trans (p88.trans (p89.trans (p90.trans (p91.trans p92)))))),⟨⟨h.live,h.sp,?_,h.dst,h.stable,h.progress,h.seed⟩,?_,?_⟩⟩
  · change z92.pc+4 = _
    rw [pc92,atByte,BitVec.add_assoc];rfl
  · change z92.pc+(-1216) = _
    rw [pc92,expandPC];bv_omega
  · have first : t.sp+96 = spot s 1600 := by rw [h.sp];exact workAdd s 96
    have lab : z86.pc+4148 = base+4492 := by
      rw [pc86];bv_omega
    have buf : t.sp+128 = spot s 1632 := by rw [h.sp];exact workAdd s 128
    change Quic.ExpandLabel.Args.mk (t.sp+96) (z86.pc+4148) 9 0 0 32 (t.sp+128) = _
    rw [first,lab,buf]
    have pool : base+4492 = atByte (base+4472) 20 := by unfold atByte;rw [BitVec.add_assoc];rfl
    rw [pool];rfl

#print axioms clientExpand

def clientDeriveLog (base : Address) : List Event :=
  [⟨base+372,4,[]⟩,⟨base+376,4,[]⟩,⟨base+380,4,[]⟩]

theorem clientDerive (e : Entry os base s)
    (h : Phase base s t 372 done) (key : keyAt base s t .client) :
    ∃ u, Path (win os) base t (clientDeriveLog base) u ∧ ForDerive base s u .client 384 done := by
  have code := h.stable.code e
  let z93 := t
  have pc93 : z93.pc = base+372 := h.pc
  have p93 := one (s:=z93) (k:=93) code (by decide) pc93 h.live (dec93 (win os)) (op93_eq _ z93)
  let z94 := op93 z93
  have pc94 : z94.pc = base+376 := by
    change z93.pc+4 = _
    rw [pc93,BitVec.add_assoc];rfl
  have p94 := one (s:=z94) (k:=94) code (by decide) pc94 h.live (dec94 (win os)) (op94_eq _ z94)
  let z95 := op94 z94
  have pc95 : z95.pc = base+380 := by
    change z94.pc+4 = _
    rw [pc94,BitVec.add_assoc];rfl
  have p95 := one (s:=z95) (k:=95) code (by decide) pc95 h.live (dec95 (win os)) (op95_eq _ z95)
  refine ⟨_,p93.trans (p94.trans p95),⟨⟨h.live,h.sp,?_,h.dst,h.stable,h.progress,h.seed⟩,?_,?_,key⟩⟩
  · change z95.pc+4 = _
    rw [pc95,atByte,BitVec.add_assoc];rfl
  · change z95.pc+(-652) = _
    rw [pc95,derivePC];bv_omega
  · have first : t.sp+128 = spot s 1632 := by rw [h.sp];exact workAdd s 128
    change Quic.DeriveKeys.Args.mk (t.sp+128) (reg t 20+0) (derivePC base+4782) = _
    have pool : derivePC base+4782 = atByte (base+4472) 38 := by unfold derivePC atByte;bv_omega
    rw [first,h.dst,pool]
    rfl

#print axioms clientDerive

end Quic.InitialDerive.ARM64
