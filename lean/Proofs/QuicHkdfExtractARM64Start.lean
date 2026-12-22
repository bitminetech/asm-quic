import Proofs.QuicHkdfExtractARM64Link
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Crypto.HMACSHA256.ARM64 (routineAddress programAt localBodies shaAddress entry finish key EntryCode)
open Crypto.HKDFSHA256.ARM64 (extract extractProgram events)
open Crypto.ARM64.Imported (codeLoaded_of_cells program_code_length InstructionObservation)


def launchLog (base : Address) (s : State) : List Event :=
  [⟨base+360,4,[]⟩,
   ⟨base+364,4,[(.write,work s+112,8)]⟩,
   ⟨base+368,4,[]⟩,
   ⟨base+372,4,[]⟩,
   ⟨base+376,4,[]⟩,
   ⟨base+380,4,[]⟩,
   ⟨base+384,4,[]⟩]

theorem launch (e : Entry os base s) (h : At base s t 360) (hd : Headers s t.mem)
    (first : Filled s.mem.read8 t.mem.read8 (reg s 0) (spot s 840))
    (second : Filled s.mem.read8 t.mem.read8 (reg s 1) (spot s 896)) :
    ∃ u, Path (win os) base t (launchLog base s) u ∧ Linked os base s u := by
  let z90 := t
  have pc90 : z90.pc = base+360 := h.pc
  have sp := h.sp
  have f90 := h.fixed
  have p90 := one (s:=z90) (k:=90) (f90.code e) (by decide) pc90 h.live (dec90 (win os))
    (op90_eq _ z90)
  let z91 := op90 z90
  have pc91 : z91.pc = base+364 := by
    change z90.pc+4 = _
    rw [pc90,BitVec.add_assoc];rfl
  have sp91 : z91.sp = work s := sp
  have a91 : z91.sp+112 = spot s 928 := by
    rw [sp91];exact workAdd s 112
  have g91 : z91.mem.canWrite (z91.sp+112) 8 = true := by
    rw [a91];exact f90.permit e (by decide)
  have p91 := one (s:=z91) (k:=91) (f90.code e) (by decide) pc91 h.live (dec91 (win os))
    (op91_eq _ z91 (workAlign e sp91) g91)
  change Path (win os) base z91 [⟨base+364,4,[(.write,z91.sp+112,8)]⟩] _ at p91
  rw [sp91] at p91
  let z92 := op91 z91
  have pc92 : z92.pc = base+368 := by
    change z91.pc+4 = _
    rw [pc91,BitVec.add_assoc];rfl
  have mem92 : z92.mem = z90.mem.write64 (spot s 928) (160) := by
    rw [← a91];rfl
  have d92 : Changed s 928 8 z90.mem z92.mem := by
    rw [mem92];exact stored e _ _ (by decide)
  have f92 : Local s z92.mem := f90.next e d92 (by decide) (by decide) (by decide)
  have p92 := one (s:=z92) (k:=92) (f92.code e) (by decide) pc92 h.live (dec92 (win os))
    (op92_eq _ z92)
  let z93 := op92 z92
  have pc93 : z93.pc = base+372 := by
    change z92.pc+4 = _
    rw [pc92,BitVec.add_assoc];rfl
  have p93 := one (s:=z93) (k:=93) (f92.code e) (by decide) pc93 h.live (dec93 (win os))
    (op93_eq _ z93)
  let z94 := op93 z93
  have pc94 : z94.pc = base+376 := by
    change z93.pc+4 = _
    rw [pc93,BitVec.add_assoc];rfl
  have p94 := one (s:=z94) (k:=94) (f92.code e) (by decide) pc94 h.live (dec94 (win os))
    (op94_eq _ z94)
  let z95 := op94 z94
  have pc95 : z95.pc = base+380 := by
    change z94.pc+4 = _
    rw [pc94,BitVec.add_assoc];rfl
  have p95 := one (s:=z95) (k:=95) (f92.code e) (by decide) pc95 h.live (dec95 (win os))
    (op95_eq _ z95)
  let z96 := op95 z95
  have pc96 : z96.pc = base+384 := by
    change z95.pc+4 = _
    rw [pc95,BitVec.add_assoc];rfl
  have p96 := one (s:=z96) (k:=96) (f92.code e) (by decide) pc96 h.live (dec96 (win os))
    (op96_eq (win os) _ z96)
  let z97 := op96 (win os) z96
  have port : z97.pc = routineAddress (hmacPC (win os) base) extract := by
    change z96.pc+(if win os then -51344 else 57008) = _
    rw [pc96,BitVec.add_assoc,routineAddress,hmacPC]
    cases win os
    · change base+(384+57008) = base+57088+304
      rw [BitVec.add_assoc];rfl
    · change base+(384+(-51344)) = base-51264+304
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  have cap : z92.mem.read64 (spot s 928) = 160 := by rw [mem92,word_roundtrip]
  refine ⟨z97,p90.trans (p91.trans (p92.trans (p93.trans (p94.trans (p95.trans (p96)))))),
    prepared e f92 h.live port h.sp ?_ ?_ ?_ h.dst
      (hd.keep e d92 (by decide) (by decide) (by decide))
      (first.keep (d92.delta.payload (k:=840) e.stack (by decide) (by decide) (by decide)))
      (second.keep (d92.delta.payload (k:=896) e.stack (by decide) (by decide) (by decide)))
      cap ?_⟩
  · change t.sp+0 = _
    rw [sp];exact workAdd s 0
  · change t.sp+56 = _
    rw [sp];exact workAdd s 56
  · change t.sp+112 = _
    rw [sp];exact workAdd s 112
  · change z96.pc+4 = _
    rw [pc96,BitVec.add_assoc];rfl

def startLog (base : Address) (s : State) : List Segment :=
  [.body (initLog base s),.body (clearLog28 base s),.zero (zeroLog base s 840),
    .body (clearLog33 base s),.zero (zeroLog base s 896)] ++
    (selectLog38 base s ++ (selectLog64 base s ++ [.body (launchLog base s)]))

theorem stage (e : Entry os base s) :
    ∃ u, Outer (win os) base s (startLog base s) u ∧ Linked os base s u := by
  obtain ⟨a,beginning,at28,hd⟩ := initHeaders e
  obtain ⟨b,c,p1,r1,at33,hd1,zero1⟩ := clear28 e at28 hd
  obtain ⟨d,f,p2,r2,at38,hd2,zero1',zero2⟩ := clear33 e at33 hd1 zero1
  obtain ⟨g,salt,x⟩ := select38 e at38 hd2 zero1'
  have z : Cleared s g.mem 896 := fun i hi => (x.keeps i hi).trans (zero2 i hi)
  obtain ⟨k,ikm,y⟩ := select64 e x.atSite x.headers z
  obtain ⟨out,enter,started⟩ := launch e y.atSite y.headers (x.filled.keep y.keeps) y.filled
  exact ⟨out,.cons (.body beginning) (.cons (.body p1) (.cons (.zero r1)
    (.cons (.body p2) (.cons (.zero r2) (salt.trans (ikm.trans (.cons (.body enter) (.done _)))))))),started⟩

theorem sameStart (base : Address) (pub : Public s t) : startLog base s = startLog base t := by
  obtain ⟨sp,ptr,_⟩ := pub
  simp only [pointers,Inputs.mk.injEq] at ptr
  simp only [startLog,initLog,clearLog28,clearLog33,zeroLog,selectLog38,selectLog64,
    wordsLog48,wordsLog74,loopLog,checkLog39,checkLog65,both,slotLog,launchLog,copyLog,
    spot,bottom,work,sp,ptr.1,ptr.2.1]

#print axioms stage
end Quic.HkdfExtract.ARM64
