import Proofs.QuicSendVNARM64Lead
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


variable {src : Address} {pc n : Nat} {xs : List UInt8}

theorem compareCC (a b : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega


structure Moving (base : Address) (s t : State) (pc : Nat) (src : Address) (k n i : Nat)
    (xs : List UInt8) : Prop where
  atSite : At base s t (4*pc) (changed s)
  srcReg : reg t 1 = offset src i
  dstReg : reg t 0 = offset (offset (data s).slot (64+k)) i
  left : reg t 2 = BitVec.ofNat 64 (n-i)
  slot : reg t 22 = (data s).slot
  part : Payload s t.mem (k+i) (xs ++ collect s.mem.read8 src i)

theorem moveWord (e : Entry os base s) (g : Range s src (64+k) n)
    (h : Moving base s t pc src k n i xs) (fit : i+8 ≤ n) :
    let out := t.mem.write64 (reg t 0) (t.mem.read64 (reg t 1))
    Ready s out (changed s) ∧ Payload s out (k+(i+8)) (xs ++ collect s.mem.read8 src (i+8)) := by
  have r := h.atSite.ready
  have lim := g.stop
  have len := g.slot.length
  have dst : reg t 0 = offset (data s).slot (64+(k+i)) := by
    rw [h.dstReg,plus,Nat.add_assoc]
  have hi : 64+(k+i)+8 ≤ (data s).bodyEnd := by omega
  have space : (offset (data s).slot (64+(k+i))).toNat+8 ≤ 2^64 := by
    rw [g.slot.atNat (by omega)]
    have := g.slot.bytes.bound;omega
  have same := changedWord t.mem _ (t.mem.read64 (reg t 1)) (stackFree s) space
  have eq : collect (t.mem.write64 (offset (data s).slot (64+(k+i))) (t.mem.read64 (reg t 1))).read8
      (offset (data s).slot (64+(k+i))) 8 = collect s.mem.read8 (offset src i) 8 := by
    rw [eight (endian _),word_roundtrip,h.srcReg,r.stable.read e g.source fit,eight (endian _)]
  dsimp only
  rw [dst,join _ _ i 8,← List.append_assoc,← Nat.add_assoc k]
  exact ⟨r.write e (by omega) hi _,
    h.part.append g.slot (by unfold Layout.bodyEnd at hi;omega) same eq⟩

theorem moveByte (e : Entry os base s) (g : Range s src (64+k) n)
    (h : Moving base s t pc src k n i xs) (fit : i+1 ≤ n) :
    let out := t.mem.write8 (reg t 0) (t.mem.read8 (reg t 1))
    Ready s out (changed s) ∧ Payload s out (k+(i+1)) (xs ++ collect s.mem.read8 src (i+1)) := by
  have r := h.atSite.ready
  have lim := g.stop
  unfold Layout.bodyEnd at lim
  have dst : reg t 0 = offset (data s).slot (64+(k+i)) := by
    rw [h.dstReg,plus,Nat.add_assoc]
  have eq : t.mem.read8 (reg t 1) = s.mem.read8 (offset src i) := by
    rw [h.srcReg]
    simp only [Memory.read8,r.stable.clearRead e (g.source.get i fit).1]
  dsimp only
  rw [dst,eq,join _ _ i 1,first _ _ 0,← List.append_assoc,← Nat.add_assoc k]
  exact r.emitByte e h.part (by omega) _

theorem at41 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+0]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 96)) := by
  rcases site with rfl|rfl
  · exact dec76
  · exact dec101

theorem at42 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+1]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rcases site with rfl|rfl
  · exact dec77
  · exact dec102

theorem at43 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+2]! = some (.bCond .CC 20) := by
  rcases site with rfl|rfl
  · exact dec78
  · exact dec103

theorem at44 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+3]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rcases site with rfl|rfl
  · exact dec79
  · exact dec104

theorem at45 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+4]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rcases site with rfl|rfl
  · exact dec80
  · exact dec105

theorem at46 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+5]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rcases site with rfl|rfl
  · exact dec81
  · exact dec106

theorem at47 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+6]! = some (.b (-20)) := by
  rcases site with rfl|rfl
  · exact dec82
  · exact dec107

theorem at48 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+7]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rcases site with rfl|rfl
  · exact dec83
  · exact dec108

theorem at49 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+8]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rcases site with rfl|rfl
  · exact dec84
  · exact dec109

theorem at50 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+9]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rcases site with rfl|rfl
  · exact dec85
  · exact dec110

theorem at51 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+10]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rcases site with rfl|rfl
  · exact dec86
  · exact dec111

theorem at52 (site : pc = 76 ∨ pc = 101) :
    Arm64.decode words[pc+11]! = some (.b (-16)) := by
  rcases site with rfl|rfl
  · exact dec87
  · exact dec112

theorem stepPC {i : Nat} (pc : t.pc = offset base (4*i)) :
    t.pc+4 = offset base (4*(i+1)) := by
  rw [pc,show 4*(i+1) = 4*i+4 by omega,← plus];rfl

end Quic.SendVN.ARM64
