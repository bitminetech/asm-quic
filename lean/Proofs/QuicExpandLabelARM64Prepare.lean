import Proofs.QuicExpandLabelARM64Link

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

open Crypto.HMACSHA256.ARM64 (routineAddress)
open Crypto.HKDFSHA256.ARM64 (expand)

def prepareLog (base : Address) (s : State) : List Event :=
  [⟨base+356,4,[]⟩,
   ⟨base+360,4,[(.write,work s+72,8)]⟩,
   ⟨base+364,4,[]⟩,
   ⟨base+368,4,[]⟩,
   ⟨base+372,4,[]⟩,
   ⟨base+376,4,[]⟩,
   ⟨base+380,4,[(.write,work s+56,8)]⟩,
   ⟨base+384,4,[]⟩,
   ⟨base+388,4,[(.write,work s+64,8)]⟩,
   ⟨base+392,4,[(.write,work s+160,8)]⟩,
   ⟨base+396,4,[]⟩,
   ⟨base+400,4,[(.write,work s+168,8)]⟩,
   ⟨base+404,4,[]⟩,
   ⟨base+408,4,[(.write,work s+376,8)]⟩,
   ⟨base+412,4,[]⟩,
   ⟨base+416,4,[]⟩,
   ⟨base+420,4,[]⟩,
   ⟨base+424,4,[]⟩,
   ⟨base+428,4,[]⟩,
   ⟨base+432,4,[]⟩]

theorem preparePath (e : Entry os base s) (h : At base s t 356) (f89 : Local s t.mem)
    (args : ArgsSaved s t) (data : Payload s t.mem)
    (ptr : reg t 26 = spot s 912) (last : reg t 0 = atByte (spot s 912) (total s)) :
    ∃ u, Path (win os) base t (prepareLog base s) u ∧ Linked os base s u := by
  let z89 := t
  have pc89 : z89.pc = base+356 := h.pc
  have sp := h.sp
  have p89 := one (s:=z89) (k:=89) (f89.code e) (by decide) pc89 h.live (dec89 (win os))
    (op89_eq _ z89)
  let z90 := op89 z89
  have pc90 : z90.pc = base+360 := by
    change z89.pc+4 = _
    rw [pc89,BitVec.add_assoc];rfl
  have sp90 : z90.sp = work s := sp
  have a90 : z90.sp+72 = spot s 904 := by
    rw [sp90];exact workAdd s 72
  have g90 : z90.mem.canWrite (z90.sp+72) 8 = true := by
    rw [a90];exact f89.permit e (by decide)
  have p90 := one (s:=z90) (k:=90) (f89.code e) (by decide) pc90 h.live (dec90 (win os))
    (op90_eq _ z90 (workAlign e sp90) g90)
  change Path (win os) base z90 [⟨base+360,4,[(.write,z90.sp+72,8)]⟩] _ at p90
  rw [sp90] at p90
  let z91 := op90 z90
  have pc91 : z91.pc = base+364 := by
    change z90.pc+4 = _
    rw [pc90,BitVec.add_assoc];rfl
  have mem91 : z91.mem = z89.mem.write64 (spot s 904) (BitVec.ofNat 64 (total s)) := by
    change t.mem.write64 (z90.sp+72) ((reg t 0-reg t 26).setWidth 64) = _
    rw [a90,last,ptr,atByte,BitVec.add_comm (spot s 912),BitVec.add_sub_cancel,BitVec.setWidth_eq]
  have d91 : Changed s 904 8 z89.mem z91.mem := by
    rw [mem91];exact stored e _ _ (by decide)
  have f91 : Local s z91.mem := f89.next e d91 (by decide) (by decide) (by decide)
  have p91 := one (s:=z91) (k:=91) (f91.code e) (by decide) pc91 h.live (dec91 (win os))
    (op91_eq _ z91)
  let z92 := op91 z91
  have pc92 : z92.pc = base+368 := by
    change z91.pc+4 = _
    rw [pc91,BitVec.add_assoc];rfl
  have p92 := one (s:=z92) (k:=92) (f91.code e) (by decide) pc92 h.live (dec92 (win os))
    (op92_eq _ z92)
  let z93 := op92 z92
  have pc93 : z93.pc = base+372 := by
    change z92.pc+4 = _
    rw [pc92,BitVec.add_assoc];rfl
  have p93 := one (s:=z93) (k:=93) (f91.code e) (by decide) pc93 h.live (dec93 (win os))
    (op93_eq _ z93)
  let z94 := op93 z93
  have pc94 : z94.pc = base+376 := by
    change z93.pc+4 = _
    rw [pc93,BitVec.add_assoc];rfl
  have p94 := one (s:=z94) (k:=94) (f91.code e) (by decide) pc94 h.live (dec94 (win os))
    (op94_eq _ z94)
  let z95 := op94 z94
  have pc95 : z95.pc = base+380 := by
    change z94.pc+4 = _
    rw [pc94,BitVec.add_assoc];rfl
  have sp95 : z95.sp = work s := sp
  have a95 : z95.sp+56 = spot s 888 := by
    rw [sp95];exact workAdd s 56
  have g95 : z95.mem.canWrite (z95.sp+56) 8 = true := by
    rw [a95];exact f91.permit e (by decide)
  have p95 := one (s:=z95) (k:=95) (f91.code e) (by decide) pc95 h.live (dec95 (win os))
    (op95_eq _ z95 (workAlign e sp95) g95)
  change Path (win os) base z95 [⟨base+380,4,[(.write,z95.sp+56,8)]⟩] _ at p95
  rw [sp95] at p95
  let z96 := op95 z95
  have pc96 : z96.pc = base+384 := by
    change z95.pc+4 = _
    rw [pc95,BitVec.add_assoc];rfl
  have mem96 : z96.mem = z91.mem.write64 (spot s 888) (104) := by
    have cap : reg z95 17 = 104#64 := infoCapacity z91
    change z91.mem.write64 (z95.sp+56) ((reg z95 17).setWidth 64) = _
    rw [a95,cap];rfl
  have d96 : Changed s 888 8 z91.mem z96.mem := by
    rw [mem96];exact stored e _ _ (by decide)
  have f96 : Local s z96.mem := f91.next e d96 (by decide) (by decide) (by decide)
  have p96 := one (s:=z96) (k:=96) (f96.code e) (by decide) pc96 h.live (dec96 (win os))
    (op96_eq _ z96)
  let z97 := op96 z96
  have pc97 : z97.pc = base+388 := by
    change z96.pc+4 = _
    rw [pc96,BitVec.add_assoc];rfl
  have sp97 : z97.sp = work s := sp
  have a97 : z97.sp+64 = spot s 896 := by
    rw [sp97];exact workAdd s 64
  have g97 : z97.mem.canWrite (z97.sp+64) 8 = true := by
    rw [a97];exact f96.permit e (by decide)
  have p97 := one (s:=z97) (k:=97) (f96.code e) (by decide) pc97 h.live (dec97 (win os))
    (op97_eq _ z97 (workAlign e sp97) g97)
  change Path (win os) base z97 [⟨base+388,4,[(.write,z97.sp+64,8)]⟩] _ at p97
  rw [sp97] at p97
  let z98 := op97 z97
  have pc98 : z98.pc = base+392 := by
    change z97.pc+4 = _
    rw [pc97,BitVec.add_assoc];rfl
  have mem98 : z98.mem = z96.mem.write64 (spot s 896) (24) := by
    rw [← a97];rfl
  have d98 : Changed s 896 8 z96.mem z98.mem := by
    rw [mem98];exact stored e _ _ (by decide)
  have f98 : Local s z98.mem := f96.next e d98 (by decide) (by decide) (by decide)
  have sp98 : z98.sp = work s := sp
  have a98 : z98.sp+160 = spot s 992 := by
    rw [sp98];exact workAdd s 160
  have g98 : z98.mem.canWrite (z98.sp+160) 8 = true := by
    rw [a98];exact f98.permit e (by decide)
  have p98 := one (s:=z98) (k:=98) (f98.code e) (by decide) pc98 h.live (dec98 (win os))
    (op98_eq _ z98 (workAlign e sp98) g98)
  change Path (win os) base z98 [⟨base+392,4,[(.write,z98.sp+160,8)]⟩] _ at p98
  rw [sp98] at p98
  let z99 := op98 z98
  have pc99 : z99.pc = base+396 := by
    change z98.pc+4 = _
    rw [pc98,BitVec.add_assoc];rfl
  have mem99 : z99.mem = z98.mem.write64 (spot s 992) (reg s 5) := by
    rw [← a98,← args.length];rfl
  have d99 : Changed s 992 8 z98.mem z99.mem := by
    rw [mem99];exact stored e _ _ (by decide)
  have f99 : Local s z99.mem := f98.next e d99 (by decide) (by decide) (by decide)
  have p99 := one (s:=z99) (k:=99) (f99.code e) (by decide) pc99 h.live (dec99 (win os))
    (op99_eq _ z99)
  let z100 := op99 z99
  have pc100 : z100.pc = base+400 := by
    change z99.pc+4 = _
    rw [pc99,BitVec.add_assoc];rfl
  have sp100 : z100.sp = work s := sp
  have a100 : z100.sp+168 = spot s 1000 := by
    rw [sp100];exact workAdd s 168
  have g100 : z100.mem.canWrite (z100.sp+168) 8 = true := by
    rw [a100];exact f99.permit e (by decide)
  have p100 := one (s:=z100) (k:=100) (f99.code e) (by decide) pc100 h.live (dec100 (win os))
    (op100_eq _ z100 (workAlign e sp100) g100)
  change Path (win os) base z100 [⟨base+400,4,[(.write,z100.sp+168,8)]⟩] _ at p100
  rw [sp100] at p100
  let z101 := op100 z100
  have pc101 : z101.pc = base+404 := by
    change z100.pc+4 = _
    rw [pc100,BitVec.add_assoc];rfl
  have mem101 : z101.mem = z99.mem.write64 (spot s 1000) (208) := by
    rw [← a100];rfl
  have d101 : Changed s 1000 8 z99.mem z101.mem := by
    rw [mem101];exact stored e _ _ (by decide)
  have f101 : Local s z101.mem := f99.next e d101 (by decide) (by decide) (by decide)
  have p101 := one (s:=z101) (k:=101) (f101.code e) (by decide) pc101 h.live (dec101 (win os))
    (op101_eq _ z101)
  let z102 := op101 z101
  have pc102 : z102.pc = base+408 := by
    change z101.pc+4 = _
    rw [pc101,BitVec.add_assoc];rfl
  have sp102 : z102.sp = work s := sp
  have a102 : z102.sp+376 = spot s 1208 := by
    rw [sp102];exact workAdd s 376
  have g102 : z102.mem.canWrite (z102.sp+376) 8 = true := by
    rw [a102];exact f101.permit e (by decide)
  have p102 := one (s:=z102) (k:=102) (f101.code e) (by decide) pc102 h.live (dec102 (win os))
    (op102_eq _ z102 (workAlign e sp102) g102)
  change Path (win os) base z102 [⟨base+408,4,[(.write,z102.sp+376,8)]⟩] _ at p102
  rw [sp102] at p102
  let z103 := op102 z102
  have pc103 : z103.pc = base+412 := by
    change z102.pc+4 = _
    rw [pc102,BitVec.add_assoc];rfl
  have mem103 : z103.mem = z101.mem.write64 (spot s 1208) (88) := by
    rw [← a102];rfl
  have d103 : Changed s 1208 8 z101.mem z103.mem := by
    rw [mem103];exact stored e _ _ (by decide)
  have f103 : Local s z103.mem := f101.next e d103 (by decide) (by decide) (by decide)
  have p103 := one (s:=z103) (k:=103) (f103.code e) (by decide) pc103 h.live (dec103 (win os))
    (op103_eq _ z103)
  let z104 := op103 z103
  have pc104 : z104.pc = base+416 := by
    change z103.pc+4 = _
    rw [pc103,BitVec.add_assoc];rfl
  have p104 := one (s:=z104) (k:=104) (f103.code e) (by decide) pc104 h.live (dec104 (win os))
    (op104_eq _ z104)
  let z105 := op104 z104
  have pc105 : z105.pc = base+420 := by
    change z104.pc+4 = _
    rw [pc104,BitVec.add_assoc];rfl
  have p105 := one (s:=z105) (k:=105) (f103.code e) (by decide) pc105 h.live (dec105 (win os))
    (op105_eq _ z105)
  let z106 := op105 z105
  have pc106 : z106.pc = base+424 := by
    change z105.pc+4 = _
    rw [pc105,BitVec.add_assoc];rfl
  have p106 := one (s:=z106) (k:=106) (f103.code e) (by decide) pc106 h.live (dec106 (win os))
    (op106_eq _ z106)
  let z107 := op106 z106
  have pc107 : z107.pc = base+428 := by
    change z106.pc+4 = _
    rw [pc106,BitVec.add_assoc];rfl
  have p107 := one (s:=z107) (k:=107) (f103.code e) (by decide) pc107 h.live (dec107 (win os))
    (op107_eq _ z107)
  let z108 := op107 z107
  have pc108 : z108.pc = base+432 := by
    change z107.pc+4 = _
    rw [pc107,BitVec.add_assoc];rfl
  have p108 := one (s:=z108) (k:=108) (f103.code e) (by decide) pc108 h.live (dec108 (win os))
    (op108_eq (win os) _ z108)
  let z109 := op108 (win os) z108
  have data91 := data.keep e d91 (by decide) (by decide) (by decide)
  have data96 := data91.keep e d96 (by decide) (by decide) (by decide)
  have data98 := data96.keep e d98 (by decide) (by decide) (by decide)
  have data99 := data98.keep e d99 (by decide) (by decide) (by decide)
  have data101 := data99.keep e d101 (by decide) (by decide) (by decide)
  have data103 := data101.keep e d103 (by decide) (by decide) (by decide)
  have staged : Staged (bottom s) 832 z103.mem (parameters s) := by
    apply data103.staged e
    · rw [wordKept e d103 (by decide) (by decide) (by decide)]
      rw [wordKept e d101 (by decide) (by decide) (by decide)]
      rw [wordKept e d99 (by decide) (by decide) (by decide)]
      rw [wordKept e d98 (by decide) (by decide) (by decide)]
      rw [mem96,word_roundtrip]
    · rw [wordKept e d103 (by decide) (by decide) (by decide)]
      rw [wordKept e d101 (by decide) (by decide) (by decide)]
      rw [wordKept e d99 (by decide) (by decide) (by decide)]
      rw [mem98,word_roundtrip]
    · rw [wordKept e d103 (by decide) (by decide) (by decide)]
      rw [wordKept e d101 (by decide) (by decide) (by decide)]
      rw [wordKept e d99 (by decide) (by decide) (by decide)]
      rw [wordKept e d98 (by decide) (by decide) (by decide)]
      rw [wordKept e d96 (by decide) (by decide) (by decide)]
      rw [mem91,word_roundtrip]
    · rw [wordKept e d103 (by decide) (by decide) (by decide)]
      rw [wordKept e d101 (by decide) (by decide) (by decide)]
      rw [mem99,word_roundtrip]
    · rw [wordKept e d103 (by decide) (by decide) (by decide)]
      rw [mem101,word_roundtrip]
    · rw [mem103,word_roundtrip]
  have pc : z109.pc = routineAddress (hmacPC (win os) base) expand := by
    change z108.pc + (if win os then -34144 else 74208) = _
    rw [pc108,routineAddress,hmacPC]
    cases win os <;> simp only [Bool.false_eq_true,if_false,if_true,BitVec.sub_eq_add_neg,BitVec.add_assoc] <;> rfl
  have lr : z109.readReg64 .lr = base+436 := by
    change z108.pc+4 = _
    rw [pc108,BitVec.add_assoc];rfl
  refine ⟨z109,p89.trans (p90.trans (p91.trans (p92.trans (p93.trans (p94.trans (p95.trans (p96.trans (p97.trans (p98.trans (p99.trans (p100.trans (p101.trans (p102.trans (p103.trans (p104.trans (p105.trans (p106.trans (p107.trans (p108))))))))))))))))))),f103,prepared e f103 h.live pc sp ?_ ?_ ?_ ?_ ?_ staged,
    lr,args.length,args.dst⟩
  · change t.sp+0 = _
    rw [sp];exact workAdd s 0
  · change t.sp+56 = _
    rw [sp];exact workAdd s 56
  · change t.sp+160 = _
    rw [sp];exact workAdd s 160
  · change t.sp+168 = _
    rw [sp];exact workAdd s 168
  · change t.sp+376 = _
    rw [sp];exact workAdd s 376

def startLog (base : Address) (s : State) :=
  contextLog base s ++ [.body (prepareLog base s)]

theorem startPath (e : Entry os base s) :
    ∃ t, Outer (win os) base s (startLog base s) t ∧ Linked os base s t := by
  obtain ⟨t,p,h,f,args,data,ptr,last⟩ := contextPath e
  obtain ⟨u,q,next⟩ := preparePath e h f args data ptr last
  exact ⟨u,p.trans (.cons (.body q) (.done _)),next⟩

#print axioms startPath
end Quic.ExpandLabel.ARM64
