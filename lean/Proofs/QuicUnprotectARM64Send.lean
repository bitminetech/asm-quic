import Expected.QuicUnprotectARM64Return
import Proofs.QuicUnprotectARM64After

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

theorem Stable.nextPacket (h : Stable s m) (e : Entry os base s)
    (perm : Retained m l) (hit : within (pointers s).buf (pointers s).total.toNat a)
    (cells : ∀ b, b ≠ a → l.cells b = m.cells b) : Stable s l := by
  refine ⟨h.keep.trans perm,?_⟩
  intro b hb
  refine (cells b ?_).trans (h.frame b hb)
  rintro rfl
  rcases hb with f|saved
  · exact f.2 (.inl hit)
  · apply e.buffers.packet.apart _ hit
    rw [within,e.low];have := e.room;omega

structure Sending (base : Address) (s t : State) (pc k : Nat) : Prop where
  rip : t.pc = atByte base pc
  live : t.status = .Running
  sp : t.sp = stack s
  buf : reg t 20 = reg s 1
  source : reg t 9 = (pointers s).hp.sample
  window : reg t 10 = (pointers s).window
  stable : Stable s t.mem
  data : Scattering (bottom s) 1728 (pointers s) s.mem.read8 t.mem.read8 k

def sendStart (base : Address) : List Event := [⟨base+276,4,[]⟩,⟨base+280,4,[]⟩]

theorem beginSend (e : Entry os base s) (h : Unmasked base s t) :
    ∃ u, Path (win os) base t (sendStart base) u ∧ Sending base s u 284 0 := by
  have code := h.stable.code e
  let v69 := t
  have c69 := h.pc
  have p69 := one (s:=v69) (k:=69) code (by decide) c69 h.live (dec69 (win os)) (op69_eq _ _)
  let v70 := op69 v69
  have c70 : v70.pc = base+280 := by
    change v69.pc+4 = _
    rw [c69,BitVec.add_assoc];rfl
  have p70 := one (s:=v70) (k:=70) code (by decide) c70 h.live (dec70 (win os)) (op70_eq _ _)
  let v71 := op70 v70
  have c71 : v71.pc = base+284 := by
    change v70.pc+4 = _
    rw [c70,BitVec.add_assoc];rfl
  refine ⟨_,p69.trans p70,c71,h.live,h.sp,h.buf,?_,?_,h.stable,h.data⟩
  · change reg t 24+3368 = _;rw [h.work];rfl
  · change reg t 20+reg t 21 = _;rw [h.buf,h.pn];rfl

def sendLog0 (base : Address) (s : State) : List Event :=
  [⟨base+284,4,[(.read,atByte (pointers s).hp.sample 1,1)]⟩,
   ⟨base+288,4,[(.write,atByte (pointers s).window 0,1)]⟩]

theorem send0 (e : Entry os base s) (fit : (pointers s).fits) (h : Sending base s t 284 0) :
    ∃ u, Path (win os) base t (sendLog0 base s) u ∧ Sending base s u 292 1 := by
  let v71 := t
  have c71 : t.pc = base+284 := h.rip
  have code := h.stable.code e
  have srcAddr : reg t 9+1 = atByte (pointers s).hp.sample (1+0) := by rw [h.source];rfl
  have dstAddr : reg t 10 = atByte (pointers s).window 0 := by rw [h.window];simp [atByte]
  have read : t.mem.canRead (reg t 9+1) 1 = true := by
    apply h.stable.keep.readable
    rw [srcAddr]
    change s.mem.canRead (atByte (atByte (reg s 4) 3368) (1+0)) 1 = true
    rw [plus];exact e.workRead _ _ (by decide)
  have write : t.mem.canWrite (reg t 10) 1 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,dstAddr,Args.windowAt,plus]
    have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    exact e.packetWrite ((reg s 2).toNat+0) 1 (by omega)
  have p71 := one (s:=v71) (k:=71) code (by decide) c71 h.live (dec71 (win os)) (op71_eq _ _ read)
  let v72 := op71 v71
  have c72 : v72.pc = base+288 := by
    change v71.pc+4 = _
    rw [c71,BitVec.add_assoc];rfl
  have p72 := one (s:=v72) (k:=72) code (by decide) c72 h.live (dec72 (win os)) (op72_eq _ _ write)
  let v73 := op72 v72
  have c73 : v73.pc = base+292 := by
    change v72.pc+4 = _
    rw [c72,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+284,4,[(.read,reg t 9+1,1)]⟩] _ at p71
  change Path _ _ _ [⟨base+288,4,[(.write,reg t 10,1)]⟩] _ at p72
  rw [srcAddr] at p71
  rw [dstAddr] at p72
  let dst := atByte (pointers s).window 0
  have mem : v73.mem = t.mem.write8 dst (t.mem.read8 (atByte (pointers s).hp.sample (1+0))) := by
    change t.mem.write8 (reg t 10) (((t.mem.read8 (reg t 9+1)).setWidth 64).setWidth 8) = _
    rw [srcAddr,dstAddr];simp [dst,BitVec.setWidth_setWidth_of_le]
  have same : ∀ a, a ≠ dst → v73.mem.cells a = t.mem.cells a := by
    rw [mem];intro a ne;simp [Memory.write8,ne]
  have stable : Stable s v73.mem :=
    h.stable.nextPacket e (store8 (keep _))
      (e.buffers.inPacket fit (inside (e.buffers.window fit).bound (by decide))) same
  refine ⟨_,p71.trans p72,c73,h.live,h.sp,h.buf,h.source,h.window,stable,
    h.data.push e.buffers fit (by decide) ?_ (fun a ne => sameRead (same a ne))⟩
  rw [mem];simp [Memory.write8,Memory.read8,dst]

def sendLog1 (base : Address) (s : State) : List Event :=
  [⟨base+292,4,[(.read,atByte (pointers s).hp.sample 2,1)]⟩,
   ⟨base+296,4,[(.write,atByte (pointers s).window 1,1)]⟩]

theorem send1 (e : Entry os base s) (fit : (pointers s).fits) (h : Sending base s t 292 1) :
    ∃ u, Path (win os) base t (sendLog1 base s) u ∧ Sending base s u 300 2 := by
  let v73 := t
  have c73 : t.pc = base+292 := h.rip
  have code := h.stable.code e
  have srcAddr : reg t 9+2 = atByte (pointers s).hp.sample (1+1) := by rw [h.source];rfl
  have dstAddr : reg t 10+1 = atByte (pointers s).window 1 := by rw [h.window];rfl
  have read : t.mem.canRead (reg t 9+2) 1 = true := by
    apply h.stable.keep.readable
    rw [srcAddr]
    change s.mem.canRead (atByte (atByte (reg s 4) 3368) (1+1)) 1 = true
    rw [plus];exact e.workRead _ _ (by decide)
  have write : t.mem.canWrite (reg t 10+1) 1 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,dstAddr,Args.windowAt,plus]
    have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    exact e.packetWrite ((reg s 2).toNat+1) 1 (by omega)
  have p73 := one (s:=v73) (k:=73) code (by decide) c73 h.live (dec73 (win os)) (op73_eq _ _ read)
  let v74 := op73 v73
  have c74 : v74.pc = base+296 := by
    change v73.pc+4 = _
    rw [c73,BitVec.add_assoc];rfl
  have p74 := one (s:=v74) (k:=74) code (by decide) c74 h.live (dec74 (win os)) (op74_eq _ _ write)
  let v75 := op74 v74
  have c75 : v75.pc = base+300 := by
    change v74.pc+4 = _
    rw [c74,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+292,4,[(.read,reg t 9+2,1)]⟩] _ at p73
  change Path _ _ _ [⟨base+296,4,[(.write,reg t 10+1,1)]⟩] _ at p74
  rw [srcAddr] at p73
  rw [dstAddr] at p74
  let dst := atByte (pointers s).window 1
  have mem : v75.mem = t.mem.write8 dst (t.mem.read8 (atByte (pointers s).hp.sample (1+1))) := by
    change t.mem.write8 (reg t 10+1) (((t.mem.read8 (reg t 9+2)).setWidth 64).setWidth 8) = _
    rw [srcAddr,dstAddr];simp [dst,BitVec.setWidth_setWidth_of_le]
  have same : ∀ a, a ≠ dst → v75.mem.cells a = t.mem.cells a := by
    rw [mem];intro a ne;simp [Memory.write8,ne]
  have stable : Stable s v75.mem :=
    h.stable.nextPacket e (store8 (keep _))
      (e.buffers.inPacket fit (inside (e.buffers.window fit).bound (by decide))) same
  refine ⟨_,p73.trans p74,c75,h.live,h.sp,h.buf,h.source,h.window,stable,
    h.data.push e.buffers fit (by decide) ?_ (fun a ne => sameRead (same a ne))⟩
  rw [mem];simp [Memory.write8,Memory.read8,dst]

def sendLog2 (base : Address) (s : State) : List Event :=
  [⟨base+300,4,[(.read,atByte (pointers s).hp.sample 3,1)]⟩,
   ⟨base+304,4,[(.write,atByte (pointers s).window 2,1)]⟩]

theorem send2 (e : Entry os base s) (fit : (pointers s).fits) (h : Sending base s t 300 2) :
    ∃ u, Path (win os) base t (sendLog2 base s) u ∧ Sending base s u 308 3 := by
  let v75 := t
  have c75 : t.pc = base+300 := h.rip
  have code := h.stable.code e
  have srcAddr : reg t 9+3 = atByte (pointers s).hp.sample (1+2) := by rw [h.source];rfl
  have dstAddr : reg t 10+2 = atByte (pointers s).window 2 := by rw [h.window];rfl
  have read : t.mem.canRead (reg t 9+3) 1 = true := by
    apply h.stable.keep.readable
    rw [srcAddr]
    change s.mem.canRead (atByte (atByte (reg s 4) 3368) (1+2)) 1 = true
    rw [plus];exact e.workRead _ _ (by decide)
  have write : t.mem.canWrite (reg t 10+2) 1 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,dstAddr,Args.windowAt,plus]
    have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    exact e.packetWrite ((reg s 2).toNat+2) 1 (by omega)
  have p75 := one (s:=v75) (k:=75) code (by decide) c75 h.live (dec75 (win os)) (op75_eq _ _ read)
  let v76 := op75 v75
  have c76 : v76.pc = base+304 := by
    change v75.pc+4 = _
    rw [c75,BitVec.add_assoc];rfl
  have p76 := one (s:=v76) (k:=76) code (by decide) c76 h.live (dec76 (win os)) (op76_eq _ _ write)
  let v77 := op76 v76
  have c77 : v77.pc = base+308 := by
    change v76.pc+4 = _
    rw [c76,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+300,4,[(.read,reg t 9+3,1)]⟩] _ at p75
  change Path _ _ _ [⟨base+304,4,[(.write,reg t 10+2,1)]⟩] _ at p76
  rw [srcAddr] at p75
  rw [dstAddr] at p76
  let dst := atByte (pointers s).window 2
  have mem : v77.mem = t.mem.write8 dst (t.mem.read8 (atByte (pointers s).hp.sample (1+2))) := by
    change t.mem.write8 (reg t 10+2) (((t.mem.read8 (reg t 9+3)).setWidth 64).setWidth 8) = _
    rw [srcAddr,dstAddr];simp [dst,BitVec.setWidth_setWidth_of_le]
  have same : ∀ a, a ≠ dst → v77.mem.cells a = t.mem.cells a := by
    rw [mem];intro a ne;simp [Memory.write8,ne]
  have stable : Stable s v77.mem :=
    h.stable.nextPacket e (store8 (keep _))
      (e.buffers.inPacket fit (inside (e.buffers.window fit).bound (by decide))) same
  refine ⟨_,p75.trans p76,c77,h.live,h.sp,h.buf,h.source,h.window,stable,
    h.data.push e.buffers fit (by decide) ?_ (fun a ne => sameRead (same a ne))⟩
  rw [mem];simp [Memory.write8,Memory.read8,dst]

def sendLog3 (base : Address) (s : State) : List Event :=
  [⟨base+308,4,[(.read,atByte (pointers s).hp.sample 4,1)]⟩,
   ⟨base+312,4,[(.write,atByte (pointers s).window 3,1)]⟩]

theorem send3 (e : Entry os base s) (fit : (pointers s).fits) (h : Sending base s t 308 3) :
    ∃ u, Path (win os) base t (sendLog3 base s) u ∧ Sending base s u 316 4 := by
  let v77 := t
  have c77 : t.pc = base+308 := h.rip
  have code := h.stable.code e
  have srcAddr : reg t 9+4 = atByte (pointers s).hp.sample (1+3) := by rw [h.source];rfl
  have dstAddr : reg t 10+3 = atByte (pointers s).window 3 := by rw [h.window];rfl
  have read : t.mem.canRead (reg t 9+4) 1 = true := by
    apply h.stable.keep.readable
    rw [srcAddr]
    change s.mem.canRead (atByte (atByte (reg s 4) 3368) (1+3)) 1 = true
    rw [plus];exact e.workRead _ _ (by decide)
  have write : t.mem.canWrite (reg t 10+3) 1 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,dstAddr,Args.windowAt,plus]
    have good : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    exact e.packetWrite ((reg s 2).toNat+3) 1 (by omega)
  have p77 := one (s:=v77) (k:=77) code (by decide) c77 h.live (dec77 (win os)) (op77_eq _ _ read)
  let v78 := op77 v77
  have c78 : v78.pc = base+312 := by
    change v77.pc+4 = _
    rw [c77,BitVec.add_assoc];rfl
  have p78 := one (s:=v78) (k:=78) code (by decide) c78 h.live (dec78 (win os)) (op78_eq _ _ write)
  let v79 := op78 v78
  have c79 : v79.pc = base+316 := by
    change v78.pc+4 = _
    rw [c78,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+308,4,[(.read,reg t 9+4,1)]⟩] _ at p77
  change Path _ _ _ [⟨base+312,4,[(.write,reg t 10+3,1)]⟩] _ at p78
  rw [srcAddr] at p77
  rw [dstAddr] at p78
  let dst := atByte (pointers s).window 3
  have mem : v79.mem = t.mem.write8 dst (t.mem.read8 (atByte (pointers s).hp.sample (1+3))) := by
    change t.mem.write8 (reg t 10+3) (((t.mem.read8 (reg t 9+4)).setWidth 64).setWidth 8) = _
    rw [srcAddr,dstAddr];simp [dst,BitVec.setWidth_setWidth_of_le]
  have same : ∀ a, a ≠ dst → v79.mem.cells a = t.mem.cells a := by
    rw [mem];intro a ne;simp [Memory.write8,ne]
  have stable : Stable s v79.mem :=
    h.stable.nextPacket e (store8 (keep _))
      (e.buffers.inPacket fit (inside (e.buffers.window fit).bound (by decide))) same
  refine ⟨_,p77.trans p78,c79,h.live,h.sp,h.buf,h.source,h.window,stable,
    h.data.push e.buffers fit (by decide) ?_ (fun a ne => sameRead (same a ne))⟩
  rw [mem];simp [Memory.write8,Memory.read8,dst]

end Quic.Unprotect.ARM64
