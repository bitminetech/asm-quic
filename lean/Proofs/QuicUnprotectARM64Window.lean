import Proofs.QuicUnprotectARM64Store

namespace Quic.Unprotect.ARM64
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


open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope}


open Quic.InstallKeys.ARM64 (wordRead)

def window0 (base : Address) (s : State) : List Event :=
  [⟨base+240,4,[(.read,atByte (pointers s).window 0,1)]⟩,
   ⟨base+244,4,[(.write,atByte (pointers s).hp.sample 1,1)]⟩]

theorem fill0 (e : Entry os base s) (fit : (pointers s).fits) (h : Filling base s t 240 0) :
    ∃ u, Path (win os) base t (window0 base s) u ∧ Filling base s u 248 1 := by
  let v60 := t
  have c60 : t.pc = base+240 := h.rip
  have code := h.stable.code e
  have srcAddr : reg t 10 = atByte (pointers s).window 0 := by rw [h.window];simp [atByte]
  have dstAddr : reg t 0+1 = atByte (pointers s).hp.sample (1+0) := by rw [h.dst];rfl
  have read : t.mem.canRead (reg t 10) 1 = true := by
    apply h.stable.keep.readable
    rw [srcAddr,Args.windowAt,plus]
    have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    exact e.packetRead ((reg s 2).toNat+0) 1 (by omega)
  have write : t.mem.canWrite (reg t 0+1) 1 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,dstAddr]
    change s.mem.canWrite (atByte (atByte (reg s 4) 3368) (1+0)) 1 = true
    rw [plus];exact e.workWrite _ _ (by decide)
  have p60 := one (s:=v60) (k:=60) code (by decide) c60 h.live (dec60 (win os)) (op60_eq _ _ read)
  let v61 := op60 v60
  have c61 : v61.pc = base+244 := by
    change v60.pc+4 = _
    rw [c60,BitVec.add_assoc];rfl
  have p61 := one (s:=v61) (k:=61) code (by decide) c61 h.live (dec61 (win os)) (op61_eq _ _ write)
  let v62 := op61 v61
  have c62 : v62.pc = base+248 := by
    change v61.pc+4 = _
    rw [c61,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+240,4,[(.read,reg t 10,1)]⟩] _ at p60
  change Path _ _ _ [⟨base+244,4,[(.write,reg t 0+1,1)]⟩] _ at p61
  rw [srcAddr] at p60
  rw [dstAddr] at p61
  let dst := atByte (pointers s).hp.sample (1+0)
  have mem : v62.mem = t.mem.write8 dst (t.mem.read8 (atByte (pointers s).window 0)) := by
    change t.mem.write8 (reg t 0+1) (((t.mem.read8 (reg t 10)).setWidth 64).setWidth 8) = _
    rw [srcAddr,dstAddr];simp [dst,BitVec.setWidth_setWidth_of_le]
  have same : ∀ a, a ≠ dst → v62.mem.cells a = t.mem.cells a := by
    rw [mem];intro a ne;simp [Memory.write8,ne]
  have stable : Stable s v62.mem :=
    h.stable.nextSample e (store8 (keep _)) fun a off => same a fun eq =>
      off (eq.symm ▸ (show within (pointers s).hp.sample 16 dst from inside e.buffers.dst.bound (by decide)))
  refine ⟨_,p60.trans p61,c62,h.live,h.sp,h.buf,h.pn,h.work,h.dst,h.count,h.mask,h.window,stable,
    h.data.push e.buffers fit (by decide) ?_ (fun a ne => sameRead (same a ne))⟩
  rw [mem];simp [Memory.write8,Memory.read8,dst]

def window1 (base : Address) (s : State) : List Event :=
  [⟨base+248,4,[(.read,atByte (pointers s).window 1,1)]⟩,
   ⟨base+252,4,[(.write,atByte (pointers s).hp.sample 2,1)]⟩]

theorem fill1 (e : Entry os base s) (fit : (pointers s).fits) (h : Filling base s t 248 1) :
    ∃ u, Path (win os) base t (window1 base s) u ∧ Filling base s u 256 2 := by
  let v62 := t
  have c62 : t.pc = base+248 := h.rip
  have code := h.stable.code e
  have srcAddr : reg t 10+1 = atByte (pointers s).window 1 := by rw [h.window];rfl
  have dstAddr : reg t 0+2 = atByte (pointers s).hp.sample (1+1) := by rw [h.dst];rfl
  have read : t.mem.canRead (reg t 10+1) 1 = true := by
    apply h.stable.keep.readable
    rw [srcAddr,Args.windowAt,plus]
    have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    exact e.packetRead ((reg s 2).toNat+1) 1 (by omega)
  have write : t.mem.canWrite (reg t 0+2) 1 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,dstAddr]
    change s.mem.canWrite (atByte (atByte (reg s 4) 3368) (1+1)) 1 = true
    rw [plus];exact e.workWrite _ _ (by decide)
  have p62 := one (s:=v62) (k:=62) code (by decide) c62 h.live (dec62 (win os)) (op62_eq _ _ read)
  let v63 := op62 v62
  have c63 : v63.pc = base+252 := by
    change v62.pc+4 = _
    rw [c62,BitVec.add_assoc];rfl
  have p63 := one (s:=v63) (k:=63) code (by decide) c63 h.live (dec63 (win os)) (op63_eq _ _ write)
  let v64 := op63 v63
  have c64 : v64.pc = base+256 := by
    change v63.pc+4 = _
    rw [c63,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+248,4,[(.read,reg t 10+1,1)]⟩] _ at p62
  change Path _ _ _ [⟨base+252,4,[(.write,reg t 0+2,1)]⟩] _ at p63
  rw [srcAddr] at p62
  rw [dstAddr] at p63
  let dst := atByte (pointers s).hp.sample (1+1)
  have mem : v64.mem = t.mem.write8 dst (t.mem.read8 (atByte (pointers s).window 1)) := by
    change t.mem.write8 (reg t 0+2) (((t.mem.read8 (reg t 10+1)).setWidth 64).setWidth 8) = _
    rw [srcAddr,dstAddr];simp [dst,BitVec.setWidth_setWidth_of_le]
  have same : ∀ a, a ≠ dst → v64.mem.cells a = t.mem.cells a := by
    rw [mem];intro a ne;simp [Memory.write8,ne]
  have stable : Stable s v64.mem :=
    h.stable.nextSample e (store8 (keep _)) fun a off => same a fun eq =>
      off (eq.symm ▸ (show within (pointers s).hp.sample 16 dst from inside e.buffers.dst.bound (by decide)))
  refine ⟨_,p62.trans p63,c64,h.live,h.sp,h.buf,h.pn,h.work,h.dst,h.count,h.mask,h.window,stable,
    h.data.push e.buffers fit (by decide) ?_ (fun a ne => sameRead (same a ne))⟩
  rw [mem];simp [Memory.write8,Memory.read8,dst]

def window2 (base : Address) (s : State) : List Event :=
  [⟨base+256,4,[(.read,atByte (pointers s).window 2,1)]⟩,
   ⟨base+260,4,[(.write,atByte (pointers s).hp.sample 3,1)]⟩]

theorem fill2 (e : Entry os base s) (fit : (pointers s).fits) (h : Filling base s t 256 2) :
    ∃ u, Path (win os) base t (window2 base s) u ∧ Filling base s u 264 3 := by
  let v64 := t
  have c64 : t.pc = base+256 := h.rip
  have code := h.stable.code e
  have srcAddr : reg t 10+2 = atByte (pointers s).window 2 := by rw [h.window];rfl
  have dstAddr : reg t 0+3 = atByte (pointers s).hp.sample (1+2) := by rw [h.dst];rfl
  have read : t.mem.canRead (reg t 10+2) 1 = true := by
    apply h.stable.keep.readable
    rw [srcAddr,Args.windowAt,plus]
    have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    exact e.packetRead ((reg s 2).toNat+2) 1 (by omega)
  have write : t.mem.canWrite (reg t 0+3) 1 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,dstAddr]
    change s.mem.canWrite (atByte (atByte (reg s 4) 3368) (1+2)) 1 = true
    rw [plus];exact e.workWrite _ _ (by decide)
  have p64 := one (s:=v64) (k:=64) code (by decide) c64 h.live (dec64 (win os)) (op64_eq _ _ read)
  let v65 := op64 v64
  have c65 : v65.pc = base+260 := by
    change v64.pc+4 = _
    rw [c64,BitVec.add_assoc];rfl
  have p65 := one (s:=v65) (k:=65) code (by decide) c65 h.live (dec65 (win os)) (op65_eq _ _ write)
  let v66 := op65 v65
  have c66 : v66.pc = base+264 := by
    change v65.pc+4 = _
    rw [c65,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+256,4,[(.read,reg t 10+2,1)]⟩] _ at p64
  change Path _ _ _ [⟨base+260,4,[(.write,reg t 0+3,1)]⟩] _ at p65
  rw [srcAddr] at p64
  rw [dstAddr] at p65
  let dst := atByte (pointers s).hp.sample (1+2)
  have mem : v66.mem = t.mem.write8 dst (t.mem.read8 (atByte (pointers s).window 2)) := by
    change t.mem.write8 (reg t 0+3) (((t.mem.read8 (reg t 10+2)).setWidth 64).setWidth 8) = _
    rw [srcAddr,dstAddr];simp [dst,BitVec.setWidth_setWidth_of_le]
  have same : ∀ a, a ≠ dst → v66.mem.cells a = t.mem.cells a := by
    rw [mem];intro a ne;simp [Memory.write8,ne]
  have stable : Stable s v66.mem :=
    h.stable.nextSample e (store8 (keep _)) fun a off => same a fun eq =>
      off (eq.symm ▸ (show within (pointers s).hp.sample 16 dst from inside e.buffers.dst.bound (by decide)))
  refine ⟨_,p64.trans p65,c66,h.live,h.sp,h.buf,h.pn,h.work,h.dst,h.count,h.mask,h.window,stable,
    h.data.push e.buffers fit (by decide) ?_ (fun a ne => sameRead (same a ne))⟩
  rw [mem];simp [Memory.write8,Memory.read8,dst]

def window3 (base : Address) (s : State) : List Event :=
  [⟨base+264,4,[(.read,atByte (pointers s).window 3,1)]⟩,
   ⟨base+268,4,[(.write,atByte (pointers s).hp.sample 4,1)]⟩]

theorem fill3 (e : Entry os base s) (fit : (pointers s).fits) (h : Filling base s t 264 3) :
    ∃ u, Path (win os) base t (window3 base s) u ∧ Filling base s u 272 4 := by
  let v66 := t
  have c66 : t.pc = base+264 := h.rip
  have code := h.stable.code e
  have srcAddr : reg t 10+3 = atByte (pointers s).window 3 := by rw [h.window];rfl
  have dstAddr : reg t 0+4 = atByte (pointers s).hp.sample (1+3) := by rw [h.dst];rfl
  have read : t.mem.canRead (reg t 10+3) 1 = true := by
    apply h.stable.keep.readable
    rw [srcAddr,Args.windowAt,plus]
    have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    exact e.packetRead ((reg s 2).toNat+3) 1 (by omega)
  have write : t.mem.canWrite (reg t 0+4) 1 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,dstAddr]
    change s.mem.canWrite (atByte (atByte (reg s 4) 3368) (1+3)) 1 = true
    rw [plus];exact e.workWrite _ _ (by decide)
  have p66 := one (s:=v66) (k:=66) code (by decide) c66 h.live (dec66 (win os)) (op66_eq _ _ read)
  let v67 := op66 v66
  have c67 : v67.pc = base+268 := by
    change v66.pc+4 = _
    rw [c66,BitVec.add_assoc];rfl
  have p67 := one (s:=v67) (k:=67) code (by decide) c67 h.live (dec67 (win os)) (op67_eq _ _ write)
  let v68 := op67 v67
  have c68 : v68.pc = base+272 := by
    change v67.pc+4 = _
    rw [c67,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+264,4,[(.read,reg t 10+3,1)]⟩] _ at p66
  change Path _ _ _ [⟨base+268,4,[(.write,reg t 0+4,1)]⟩] _ at p67
  rw [srcAddr] at p66
  rw [dstAddr] at p67
  let dst := atByte (pointers s).hp.sample (1+3)
  have mem : v68.mem = t.mem.write8 dst (t.mem.read8 (atByte (pointers s).window 3)) := by
    change t.mem.write8 (reg t 0+4) (((t.mem.read8 (reg t 10+3)).setWidth 64).setWidth 8) = _
    rw [srcAddr,dstAddr];simp [dst,BitVec.setWidth_setWidth_of_le]
  have same : ∀ a, a ≠ dst → v68.mem.cells a = t.mem.cells a := by
    rw [mem];intro a ne;simp [Memory.write8,ne]
  have stable : Stable s v68.mem :=
    h.stable.nextSample e (store8 (keep _)) fun a off => same a fun eq =>
      off (eq.symm ▸ (show within (pointers s).hp.sample 16 dst from inside e.buffers.dst.bound (by decide)))
  refine ⟨_,p66.trans p67,c68,h.live,h.sp,h.buf,h.pn,h.work,h.dst,h.count,h.mask,h.window,stable,
    h.data.push e.buffers fit (by decide) ?_ (fun a ne => sameRead (same a ne))⟩
  rw [mem];simp [Memory.write8,Memory.read8,dst]

def windowLog (base : Address) (s : State) : List Event :=
  window0 base s ++ window1 base s ++ window2 base s ++ window3 base s

theorem windowPath (e : Entry os base s) (fit : (pointers s).fits)
    (h : Filling base s t 240 0) :
    ∃ u, Path (win os) base t (windowLog base s) u ∧ Filling base s u 272 4 := by
  obtain ⟨_,p0,h0⟩ := fill0 e fit h
  obtain ⟨_,p1,h1⟩ := fill1 e fit h0
  obtain ⟨_,p2,h2⟩ := fill2 e fit h1
  obtain ⟨_,p3,h3⟩ := fill3 e fit h2
  exact ⟨_,((p0.trans p1).trans p2).trans p3,h3⟩

#print axioms windowPath
end Quic.Unprotect.ARM64
