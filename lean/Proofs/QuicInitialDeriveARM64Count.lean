import Proofs.QuicInitialDeriveARM64Dispatch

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


structure Setup (base : Address) (s t : State) (src : Address) (off k n : Nat) : Prop extends At base s t off where
  source : reg t 1 = src
  dest : reg t 0 = spot s k
  amount : reg t 2 = BitVec.ofNat 64 n

def saltCountLog (base : Address) (s : State) : List Event :=
  [⟨base+92,4,[(.write,work s+384,8)]⟩,⟨base+96,4,[]⟩,⟨base+100,4,[(.write,work s+392,8)]⟩]

theorem Setup.saltCount (h : Setup base s t src 92 k n) (e : Entry os base s) :
    ∃ u, Path (win os) base t (saltCountLog base s) u ∧ Armed base s u src 104 k n ∧
      Changed s 1888 8 t.mem (op23 t).mem ∧ Changed s 1896 8 (op23 t).mem u.mem := by
  let z23 := t
  have pc23 : z23.pc = base+92 := h.pc
  have sp := h.sp
  have f37 := h.fixed
  have sp23 : z23.sp = work s := sp
  have a23 : z23.sp+384 = spot s 1888 := by
    rw [sp23];exact workAdd s 384
  have g23 : z23.mem.canWrite (z23.sp+384) 8 = true := by
    rw [a23];exact f37.permit e (by decide)
  have p23 := one (s:=z23) (k:=23) (f37.code e) (by decide) pc23 h.live (dec23 (win os))
    (op23_eq _ z23 (workAlign e sp23) g23)
  change Path (win os) base z23 [⟨base+92,4,[(.write,z23.sp+384,8)]⟩] _ at p23
  rw [sp23] at p23
  let z24 := op23 z23
  have pc24 : z24.pc = base+96 := by
    change z23.pc+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have mem24 : z24.mem = t.mem.write64 (spot s 1888) (reg t 2) := by
    rw [← a23];rfl
  have d24 : Changed s 1888 8 t.mem z24.mem := by
    rw [mem24];exact stored e _ _ (by decide)
  have f24 : Local s z24.mem := f37.next e d24 (by decide) (by decide) (by decide)
  have p24 := one (s:=z24) (k:=24) (f24.code e) (by decide) pc24 h.live (dec24 (win os))
    (op24_eq _ z24)
  let z25 := op24 z24
  have pc25 : z25.pc = base+100 := by
    change z24.pc+4 = _
    rw [pc24,BitVec.add_assoc];rfl
  have sp25 : z25.sp = work s := sp
  have a25 : z25.sp+392 = spot s 1896 := by
    rw [sp25];exact workAdd s 392
  have g25 : z25.mem.canWrite (z25.sp+392) 8 = true := by
    rw [a25];exact f24.permit e (by decide)
  have p25 := one (s:=z25) (k:=25) (f24.code e) (by decide) pc25 h.live (dec25 (win os))
    (op25_eq _ z25 (workAlign e sp25) g25)
  change Path (win os) base z25 [⟨base+100,4,[(.write,z25.sp+392,8)]⟩] _ at p25
  rw [sp25] at p25
  let z26 := op25 z25
  have pc26 : z26.pc = base+104 := by
    change z25.pc+4 = _
    rw [pc25,BitVec.add_assoc];rfl
  have mem26 : z26.mem = z25.mem.write64 (spot s 1896) (reg z25 2) := by
    exact congrArg (fun p => z25.mem.write64 p (reg z25 2)) a25
  have d26 : Changed s 1896 8 z24.mem z26.mem := by
    rw [mem26];exact stored e _ _ (by decide)
  refine ⟨z26,p23.trans (p24.trans p25),⟨⟨pc26,h.live,h.sp,h.size,h.dst,h.cid,
    f24.next e d26 (by decide) (by decide) (by decide)⟩,h.source,h.dest,?_⟩,d24,d26⟩
  rw [wordKept e d26 (by decide) (by decide) (by decide),mem24,word_roundtrip,h.amount]

def cidCountLog (base : Address) (s : State) : List Event :=
  [⟨base+224,4,[(.write,work s+384,8)]⟩,⟨base+228,4,[]⟩,⟨base+232,4,[(.write,work s+392,8)]⟩]

theorem Setup.cidCount (h : Setup base s t src 224 k n) (e : Entry os base s) :
    ∃ u, Path (win os) base t (cidCountLog base s) u ∧ Armed base s u src 236 k n ∧
      Changed s 1888 8 t.mem (op56 t).mem ∧ Changed s 1896 8 (op56 t).mem u.mem := by
  let z56 := t
  have pc56 : z56.pc = base+224 := h.pc
  have sp := h.sp
  have f37 := h.fixed
  have sp56 : z56.sp = work s := sp
  have a56 : z56.sp+384 = spot s 1888 := by
    rw [sp56];exact workAdd s 384
  have g56 : z56.mem.canWrite (z56.sp+384) 8 = true := by
    rw [a56];exact f37.permit e (by decide)
  have p56 := one (s:=z56) (k:=56) (f37.code e) (by decide) pc56 h.live (dec56 (win os))
    (op56_eq _ z56 (workAlign e sp56) g56)
  change Path (win os) base z56 [⟨base+224,4,[(.write,z56.sp+384,8)]⟩] _ at p56
  rw [sp56] at p56
  let z57 := op56 z56
  have pc57 : z57.pc = base+228 := by
    change z56.pc+4 = _
    rw [pc56,BitVec.add_assoc];rfl
  have mem57 : z57.mem = t.mem.write64 (spot s 1888) (reg t 2) := by
    rw [← a56];rfl
  have d57 : Changed s 1888 8 t.mem z57.mem := by
    rw [mem57];exact stored e _ _ (by decide)
  have f57 : Local s z57.mem := f37.next e d57 (by decide) (by decide) (by decide)
  have p57 := one (s:=z57) (k:=57) (f57.code e) (by decide) pc57 h.live (dec57 (win os))
    (op57_eq _ z57)
  let z58 := op57 z57
  have pc58 : z58.pc = base+232 := by
    change z57.pc+4 = _
    rw [pc57,BitVec.add_assoc];rfl
  have sp58 : z58.sp = work s := sp
  have a58 : z58.sp+392 = spot s 1896 := by
    rw [sp58];exact workAdd s 392
  have g58 : z58.mem.canWrite (z58.sp+392) 8 = true := by
    rw [a58];exact f57.permit e (by decide)
  have p58 := one (s:=z58) (k:=58) (f57.code e) (by decide) pc58 h.live (dec58 (win os))
    (op58_eq _ z58 (workAlign e sp58) g58)
  change Path (win os) base z58 [⟨base+232,4,[(.write,z58.sp+392,8)]⟩] _ at p58
  rw [sp58] at p58
  let z59 := op58 z58
  have pc59 : z59.pc = base+236 := by
    change z58.pc+4 = _
    rw [pc58,BitVec.add_assoc];rfl
  have mem59 : z59.mem = z58.mem.write64 (spot s 1896) (reg z58 2) := by
    exact congrArg (fun p => z58.mem.write64 p (reg z58 2)) a58
  have d59 : Changed s 1896 8 z57.mem z59.mem := by
    rw [mem59];exact stored e _ _ (by decide)
  refine ⟨z59,p56.trans (p57.trans p58),⟨⟨pc59,h.live,h.sp,h.size,h.dst,h.cid,
    f57.next e d59 (by decide) (by decide) (by decide)⟩,h.source,h.dest,?_⟩,d57,d59⟩
  rw [wordKept e d59 (by decide) (by decide) (by decide),mem57,word_roundtrip,h.amount]

end Quic.InitialDerive.ARM64
