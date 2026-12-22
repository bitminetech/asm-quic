import Proofs.QuicFinishedMacARM64Init
import Proofs.QuicFinishedMacMemory

namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

structure Launch (base : Address) (s t : State) : Prop where
  pc : t.pc = expandPC base
  live : t.status = .Running
  sp : t.sp = work s
  tlsPtr : reg t 20 = tls s
  dst : reg t 22 = reg s 1
  args : Quic.ExpandLabel.ARM64.pointers t = expandArgs (pointers base s)
  link : reg t 30 = base+140
  fixed : Local s t.mem
  headers : Headers s t.mem

def front (base : Address) (s : State) := initLog base s ++
  [⟨base+108,4,[]⟩,⟨base+112,4,[]⟩,⟨base+116,4,[]⟩,⟨base+120,4,[]⟩,
   ⟨base+124,4,[]⟩,⟨base+128,4,[]⟩,⟨base+132,4,[]⟩,⟨base+136,4,[]⟩]

theorem launch (e : Entry os base s) :
    ∃ t, Path (win os) base s (front base s) t ∧ Launch base s t := by
  obtain ⟨z27,init,h,headers⟩ := initHeaders e
  have code := h.fixed.code e
  have pc27 : z27.pc = base+108 := h.pc
  have p27 := one (s:=z27) (k:=27) code (by decide) pc27 h.live (dec27 (win os))
    (op27_eq _ z27)
  let z28 := op27 z27
  have pc28 : z28.pc = base+112 := by
    change z27.pc+4 = _
    rw [pc27,BitVec.add_assoc];rfl
  have p28 := one (s:=z28) (k:=28) code (by decide) pc28 h.live (dec28 (win os))
    (op28_eq _ z28)
  let z29 := op28 z28
  have pc29 : z29.pc = base+116 := by
    change z28.pc+4 = _
    rw [pc28,BitVec.add_assoc];rfl
  have p29 := one (s:=z29) (k:=29) code (by decide) pc29 h.live (dec29 (win os))
    (op29_eq _ z29)
  let z30 := op29 z29
  have pc30 : z30.pc = base+120 := by
    change z29.pc+4 = _
    rw [pc29,BitVec.add_assoc];rfl
  have p30 := one (s:=z30) (k:=30) code (by decide) pc30 h.live (dec30 (win os))
    (op30_eq _ z30)
  let z31 := op30 z30
  have pc31 : z31.pc = base+124 := by
    change z30.pc+4 = _
    rw [pc30,BitVec.add_assoc];rfl
  have p31 := one (s:=z31) (k:=31) code (by decide) pc31 h.live (dec31 (win os))
    (op31_eq _ z31)
  let z32 := op31 z31
  have pc32 : z32.pc = base+128 := by
    change z31.pc+4 = _
    rw [pc31,BitVec.add_assoc];rfl
  have p32 := one (s:=z32) (k:=32) code (by decide) pc32 h.live (dec32 (win os))
    (op32_eq _ z32)
  let z33 := op32 z32
  have pc33 : z33.pc = base+132 := by
    change z32.pc+4 = _
    rw [pc32,BitVec.add_assoc];rfl
  have p33 := one (s:=z33) (k:=33) code (by decide) pc33 h.live (dec33 (win os))
    (op33_eq _ z33)
  let z34 := op33 z33
  have pc34 : z34.pc = base+136 := by
    change z33.pc+4 = _
    rw [pc33,BitVec.add_assoc];rfl
  have p34 := one (s:=z34) (k:=34) code (by decide) pc34 h.live (dec34 (win os))
    (op34_eq _ z34)
  let z35 := op34 z34
  have labelAddr : z28.pc + 17975 = base+18087 := by rw [pc28,BitVec.add_assoc];rfl
  have keyAddr : z27.sp+24 = spot s 1432 := by rw [h.sp];exact workAdd s 24
  refine ⟨z35,init.trans (p27.trans (p28.trans (p29.trans (p30.trans (p31.trans (p32.trans
    (p33.trans p34))))))),?_,h.live,h.sp,h.tlsPtr,h.dst,?_,?_,h.fixed,headers⟩
  · change z34.pc+(-17896) = _
    rw [pc34,expandPC,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  · change Quic.ExpandLabel.Args.mk (reg z27 21) (z28.pc+17975) 8 0 0 32 (z27.sp+24) = _
    rw [labelAddr,keyAddr,h.secret];rfl
  · change z34.pc+4 = _
    rw [pc34,BitVec.add_assoc];rfl

end Quic.FinishedMac.ARM64
