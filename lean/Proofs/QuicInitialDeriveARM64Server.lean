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

def serverExpandLog (base : Address) : List Event :=
  [⟨base+384,4,[]⟩,⟨base+388,4,[]⟩,⟨base+392,4,[]⟩,⟨base+396,4,[]⟩,
   ⟨base+400,4,[]⟩,⟨base+404,4,[]⟩,⟨base+408,4,[]⟩,⟨base+412,4,[]⟩]

theorem serverExpand (e : Entry os base s)
    (h : Phase base s t 384 done) :
    ∃ u, Path (win os) base t (serverExpandLog base) u ∧ ForExpand base s u .server 416 done := by
  have code := h.stable.code e
  let z96 := t
  have pc96 : z96.pc = base+384 := h.pc
  have p96 := one (s:=z96) (k:=96) code (by decide) pc96 h.live (dec96 (win os)) (op96_eq _ z96)
  let z97 := op96 z96
  have pc97 : z97.pc = base+388 := by
    change z96.pc+4 = _
    rw [pc96,BitVec.add_assoc];rfl
  have p97 := one (s:=z97) (k:=97) code (by decide) pc97 h.live (dec97 (win os)) (op97_eq _ z97)
  let z98 := op97 z97
  have pc98 : z98.pc = base+392 := by
    change z97.pc+4 = _
    rw [pc97,BitVec.add_assoc];rfl
  have p98 := one (s:=z98) (k:=98) code (by decide) pc98 h.live (dec98 (win os)) (op98_eq _ z98)
  let z99 := op98 z98
  have pc99 : z99.pc = base+396 := by
    change z98.pc+4 = _
    rw [pc98,BitVec.add_assoc];rfl
  have p99 := one (s:=z99) (k:=99) code (by decide) pc99 h.live (dec99 (win os)) (op99_eq _ z99)
  let z100 := op99 z99
  have pc100 : z100.pc = base+400 := by
    change z99.pc+4 = _
    rw [pc99,BitVec.add_assoc];rfl
  have p100 := one (s:=z100) (k:=100) code (by decide) pc100 h.live (dec100 (win os)) (op100_eq _ z100)
  let z101 := op100 z100
  have pc101 : z101.pc = base+404 := by
    change z100.pc+4 = _
    rw [pc100,BitVec.add_assoc];rfl
  have p101 := one (s:=z101) (k:=101) code (by decide) pc101 h.live (dec101 (win os)) (op101_eq _ z101)
  let z102 := op101 z101
  have pc102 : z102.pc = base+408 := by
    change z101.pc+4 = _
    rw [pc101,BitVec.add_assoc];rfl
  have p102 := one (s:=z102) (k:=102) code (by decide) pc102 h.live (dec102 (win os)) (op102_eq _ z102)
  let z103 := op102 z102
  have pc103 : z103.pc = base+412 := by
    change z102.pc+4 = _
    rw [pc102,BitVec.add_assoc];rfl
  have p103 := one (s:=z103) (k:=103) code (by decide) pc103 h.live (dec103 (win os)) (op103_eq _ z103)
  refine ⟨_,p96.trans (p97.trans (p98.trans (p99.trans (p100.trans (p101.trans (p102.trans p103)))))),⟨⟨h.live,h.sp,?_,h.dst,h.stable,h.progress,h.seed⟩,?_,?_⟩⟩
  · change z103.pc+4 = _
    rw [pc103,atByte,BitVec.add_assoc];rfl
  · change z103.pc+(-1260) = _
    rw [pc103,expandPC];bv_omega
  · have first : t.sp+96 = spot s 1600 := by rw [h.sp];exact workAdd s 96
    have lab : z97.pc+4113 = base+4501 := by
      rw [pc97];bv_omega
    have buf : t.sp+128 = spot s 1632 := by rw [h.sp];exact workAdd s 128
    change Quic.ExpandLabel.Args.mk (t.sp+96) (z97.pc+4113) 9 0 0 32 (t.sp+128) = _
    rw [first,lab,buf]
    have pool : base+4501 = atByte (base+4472) 29 := by unfold atByte;rw [BitVec.add_assoc];rfl
    rw [pool];rfl

#print axioms serverExpand

def serverDeriveLog (base : Address) : List Event :=
  [⟨base+416,4,[]⟩,⟨base+420,4,[]⟩,⟨base+424,4,[]⟩]

theorem serverDerive (e : Entry os base s)
    (h : Phase base s t 416 done) (key : keyAt base s t .server) :
    ∃ u, Path (win os) base t (serverDeriveLog base) u ∧ ForDerive base s u .server 428 done := by
  have code := h.stable.code e
  let z104 := t
  have pc104 : z104.pc = base+416 := h.pc
  have p104 := one (s:=z104) (k:=104) code (by decide) pc104 h.live (dec104 (win os)) (op104_eq _ z104)
  let z105 := op104 z104
  have pc105 : z105.pc = base+420 := by
    change z104.pc+4 = _
    rw [pc104,BitVec.add_assoc];rfl
  have p105 := one (s:=z105) (k:=105) code (by decide) pc105 h.live (dec105 (win os)) (op105_eq _ z105)
  let z106 := op105 z105
  have pc106 : z106.pc = base+424 := by
    change z105.pc+4 = _
    rw [pc105,BitVec.add_assoc];rfl
  have p106 := one (s:=z106) (k:=106) code (by decide) pc106 h.live (dec106 (win os)) (op106_eq _ z106)
  refine ⟨_,p104.trans (p105.trans p106),⟨⟨h.live,h.sp,?_,h.dst,h.stable,h.progress,h.seed⟩,?_,?_,key⟩⟩
  · change z106.pc+4 = _
    rw [pc106,atByte,BitVec.add_assoc];rfl
  · change z106.pc+(-696) = _
    rw [pc106,derivePC];bv_omega
  · have first : t.sp+128 = spot s 1632 := by rw [h.sp];exact workAdd s 128
    change Quic.DeriveKeys.Args.mk (t.sp+128) (reg t 20+48) (derivePC base+4782) = _
    have pool : derivePC base+4782 = atByte (base+4472) 38 := by unfold derivePC atByte;bv_omega
    rw [first,h.dst,pool]
    rfl

#print axioms serverDerive

end Quic.InitialDerive.ARM64
