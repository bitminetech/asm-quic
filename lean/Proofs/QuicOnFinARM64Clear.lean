import Proofs.QuicOnFinARM64Result
namespace Quic.OnFin.ARM64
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


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)

def endLog (base sp : Address) : List Event :=
  [⟨base+140,4,[(.read,sp+72,8)]⟩,⟨base+144,4,[]⟩,
   ⟨base+148,4,[(.write,sp,16)]⟩,⟨base+152,4,[(.write,sp+16,16)]⟩,
   ⟨base+156,4,[(.write,sp+32,16)]⟩,⟨base+160,4,[(.write,sp+48,16)]⟩,
   ⟨base+164,4,[]⟩,⟨base+168,4,[]⟩,⟨base+172,4,[]⟩]

theorem exitPath (e : Entry os base s) (h : Compared base s t) :
    ∃ v, Path base t (endLog base (work s) ++ finishLog base s) v ∧ Exit base s v := by
  let z35 := t
  have pc35 := h.pc
  have code := h.clean.stable.code e
  have al := workAlign e h.sp
  have grant : t.mem.canRead (t.sp+72) 8 = true := by
    rw [h.sp];exact grantR h.clean.stable.keep e (i:=72) (by decide)
  have c37 := h.clean
  have p35 := one (s:=z35) (k:=35) code (by decide) pc35 h.live dec35
    (op35_eq _ z35 al grant)
  let z36 := op35 z35
  have pc36 : z36.pc = base+144 := by
    change z35.pc+4 = _
    rw [pc35,BitVec.add_assoc];rfl
  have p36 := one (s:=z36) (k:=36) code (by decide) pc36 h.live dec36
    (op36_eq _ z36)
  let z37 := op36 z36
  have pc37 : z37.pc = base+148 := by
    change z36.pc+4 = _
    rw [pc36,BitVec.add_assoc];rfl
  have w37 := pairGrant e c37 h.sp 0 (by decide)
  have p37 := one (s:=z37) (k:=37) (c37.stable.code e) (by decide) pc37 h.live dec37
    (op37_eq _ z37 al w37.1 w37.2)
  let z38 := op37 z37
  have pc38 : z38.pc = base+152 := by
    change z37.pc+4 = _
    rw [pc37,BitVec.add_assoc];rfl
  have c38 : Clean s z38.mem := c37.pair e h.sp (i:=0) (by decide)
  have w38 := pairGrant e c38 h.sp 16 (by decide)
  have p38 := one (s:=z38) (k:=38) (c38.stable.code e) (by decide) pc38 h.live dec38
    (op38_eq _ z38 al w38.1 w38.2)
  let z39 := op38 z38
  have pc39 : z39.pc = base+156 := by
    change z38.pc+4 = _
    rw [pc38,BitVec.add_assoc];rfl
  have c39 : Clean s z39.mem := c38.pair e h.sp (i:=16) (by decide)
  have w39 := pairGrant e c39 h.sp 32 (by decide)
  have p39 := one (s:=z39) (k:=39) (c39.stable.code e) (by decide) pc39 h.live dec39
    (op39_eq _ z39 al w39.1 w39.2)
  let z40 := op39 z39
  have pc40 : z40.pc = base+160 := by
    change z39.pc+4 = _
    rw [pc39,BitVec.add_assoc];rfl
  have c40 : Clean s z40.mem := c39.pair e h.sp (i:=32) (by decide)
  have w40 := pairGrant e c40 h.sp 48 (by decide)
  have p40 := one (s:=z40) (k:=40) (c40.stable.code e) (by decide) pc40 h.live dec40
    (op40_eq _ z40 al w40.1 w40.2)
  let z41 := op40 z40
  have pc41 : z41.pc = base+164 := by
    change z40.pc+4 = _
    rw [pc40,BitVec.add_assoc];rfl
  have c41 : Clean s z41.mem := c40.pair e h.sp (i:=48) (by decide)
  have p41 := one (s:=z41) (k:=41) (c41.stable.code e) (by decide) pc41 h.live dec41
    (op41_eq _ z41)
  let z42 := op41 z41
  have pc42 : z42.pc = base+168 := by
    change z41.pc+4 = _
    rw [pc41,BitVec.add_assoc];rfl
  have p42 := one (s:=z42) (k:=42) (c41.stable.code e) (by decide) pc42 h.live dec42
    (op42_eq _ z42)
  let z43 := op42 z42
  have pc43 : z43.pc = base+172 := by
    change z42.pc+4 = _
    rw [pc42,BitVec.add_assoc];rfl
  have p43 := one (s:=z43) (k:=43) (c41.stable.code e) (by decide) pc43 h.live dec43
    (op43_eq _ z43)
  let u := op43 z43
  have pc : u.pc = base+180 := by change z43.pc+8 = _;rw [pc43,BitVec.add_assoc];rfl
  have answer : reg u 0 = status (pointers base s) (count s) s.mem.read8 := by
    change mask (t.mem.read64 (t.sp+72)) = _
    rw [h.sp];exact h.result
  have path := p35.trans (p36.trans (p37.trans (p38.trans (p39.trans (p40.trans
    (p41.trans (p42.trans p43)))))))
  change Path base t (endLog base t.sp) u at path
  rw [h.sp] at path
  obtain ⟨v,last,post⟩ := finish e pc h.live h.sp c41.stable answer c41.frame
  exact ⟨v,path.trans last,post⟩

end Quic.OnFin.ARM64
