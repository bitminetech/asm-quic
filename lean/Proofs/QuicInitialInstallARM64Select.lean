import Proofs.QuicSendVNAlign
import Proofs.QuicInitialInstallARM64Stage
namespace Quic.InitialInstall.ARM64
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



open Quic.InstallKeys (Direction)
open Quic.InstallKeys.ARM64 (wordRead)
variable {d : Direction} {done : List UInt8}


theorem eqRole (x : Address) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~0) true).2 = decide (x = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds,AddWithCarry64,← BitVec.toNat_inj]
  have := x.isLt
  omega

def rxSelectLog (base : Address) (s : State) : List Event :=
  [⟨base+44,4,[]⟩,⟨base+48,4,[(.read,reg s 19+16,8)]⟩,⟨base+52,4,[]⟩,⟨base+56,4,[]⟩,⟨base+60,4,[]⟩,⟨base+64,4,[]⟩,⟨base+68,4,[]⟩,⟨base+72,4,[]⟩]

theorem rxSelect (e : Entry os base s) (h : Ready base s t) :
    ∃ u, Path (win os) base t (rxSelectLog base s) u ∧ Selected base s u [] .rx 76 := by
  let z11 := t
  have c11 : z11.pc = base+44 := h.pc
  have code := h.stable.code e
  have p11 := one (s:=z11) (k:=11) code (by decide) c11 h.live (dec11 (win os)) (op11_eq _ _)
  let z12 := op11 z11
  have c12 : z12.pc = base+48 := by change z11.pc+4 = _;rw [c11,BitVec.add_assoc];rfl
  have conn : reg z12 19 = reg s 19 := h.conn
  have grant : z12.mem.canRead (reg z12 19+16) 8 = true := by
    rw [conn];exact h.stable.keep.readable _ _ e.roleRead
  have roleEq : z12.mem.read64 (reg z12 19+16) = role (pointers base s) s.mem.read8 := by
    rw [conn]
    change t.mem.read64 _ = _
    rw [wordRead]
    exact h.data.progress.roleEq e.buffers (by decide)
  have p12 := one (s:=z12) (k:=12) code (by decide) c12 h.live (dec12 (win os)) (op12_eq _ _ grant)
  let z13 := op12 z12
  have c13 : z13.pc = base+52 := by change z12.pc+4 = _;rw [c12,BitVec.add_assoc];rfl
  have p13 := one (s:=z13) (k:=13) code (by decide) c13 h.live (dec13 (win os)) (op13_eq _ _)
  let z14 := op13 z13
  have c14 : z14.pc = base+56 := by change z13.pc+4 = _;rw [c13,BitVec.add_assoc];rfl
  have p14 := one (s:=z14) (k:=14) code (by decide) c14 h.live (dec14 (win os)) (op14_eq _ _)
  let z15 := op14 z14
  have c15 : z15.pc = base+60 := by change z14.pc+4 = _;rw [c14,BitVec.add_assoc];rfl
  have p15 := one (s:=z15) (k:=15) code (by decide) c15 h.live (dec15 (win os)) (op15_eq _ _)
  let z16 := op15 z15
  have c16 : z16.pc = base+64 := by change z15.pc+4 = _;rw [c15,BitVec.add_assoc];rfl
  have p16 := one (s:=z16) (k:=16) code (by decide) c16 h.live (dec16 (win os)) (op16_eq _ _)
  let z17 := op16 z16
  have c17 : z17.pc = base+68 := by change z16.pc+4 = _;rw [c16,BitVec.add_assoc];rfl
  have p17 := one (s:=z17) (k:=17) code (by decide) c17 h.live (dec17 (win os)) (op17_eq _ _)
  let z18 := op17 z17
  have c18 : z18.pc = base+72 := by change z17.pc+4 = _;rw [c17,BitVec.add_assoc];rfl
  have p18 := one (s:=z18) (k:=18) code (by decide) c18 h.live (dec18 (win os)) (op18_eq _ _)
  let z19 := op18 z18
  have c19 : z19.pc = base+76 := by change z18.pc+4 = _;rw [c18,BitVec.add_assoc];rfl
  change Path _ _ z12 [⟨base+48,4,[(.read,reg z12 19+16,8)]⟩] z13 at p12
  rw [conn] at p12
  have space : reg z19 20 = reg s 19+344 := congrArg (· + 344) h.conn
  have client : reg z19 21 = spot s 1904 := (BitVec.add_zero _).trans h.sp
  have server : reg z19 22 = spot s 1952 := by
    change t.sp+48 = _;rw [h.sp];exact plus _ 1904 48
  have held : Held base s z19 [] := ⟨h.data,h.live,h.stable,h.sp,h.conn,space,client,server⟩
  refine ⟨z19,p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18))))))),held,c19,?_,?_,rfl⟩
  · change (if ConditionHolds .EQ (AddWithCarry64 (z12.mem.read64 (reg z12 19+16)) (~~~0) true).2 then reg z19 22 else reg z19 21) = _
    rw [roleEq,eqRole,held.client,held.server]
    simp only [source,fromKey,side,Quic.InstallKeys.choose,decide_eq_true_eq]
    split <;> simp only [Quic.InitialDerive.Side.start,spot,plus] <;> rfl
  · change reg z19 20+272 = _
    rw [held.space];rfl

def txSelectLog (base : Address) (s : State) : List Event :=
  [⟨base+164,4,[(.read,reg s 19+16,8)]⟩,⟨base+168,4,[]⟩,⟨base+172,4,[]⟩,⟨base+176,4,[]⟩,⟨base+180,4,[]⟩]

theorem txSelect (e : Entry os base s) (h : Held base s t done) (pc : t.pc = base+164) (len : done.length ≤ 96) :
    ∃ u, Path (win os) base t (txSelectLog base s) u ∧ Selected base s u done .tx 184 := by
  let z41 := t
  have c41 : z41.pc = base+164 := pc
  have code := h.stable.code e
  have conn : reg z41 19 = reg s 19 := h.conn
  have grant : z41.mem.canRead (reg z41 19+16) 8 = true := by
    rw [conn];exact h.stable.keep.readable _ _ e.roleRead
  have roleEq : z41.mem.read64 (reg z41 19+16) = role (pointers base s) s.mem.read8 := by
    rw [conn]
    change t.mem.read64 _ = _
    rw [wordRead]
    exact h.data.progress.roleEq e.buffers len
  have p41 := one (s:=z41) (k:=41) code (by decide) c41 h.live (dec41 (win os)) (op41_eq _ _ grant)
  let z42 := op41 z41
  have c42 : z42.pc = base+168 := by change z41.pc+4 = _;rw [c41,BitVec.add_assoc];rfl
  have p42 := one (s:=z42) (k:=42) code (by decide) c42 h.live (dec42 (win os)) (op42_eq _ _)
  let z43 := op42 z42
  have c43 : z43.pc = base+172 := by change z42.pc+4 = _;rw [c42,BitVec.add_assoc];rfl
  have p43 := one (s:=z43) (k:=43) code (by decide) c43 h.live (dec43 (win os)) (op43_eq _ _)
  let z44 := op43 z43
  have c44 : z44.pc = base+176 := by change z43.pc+4 = _;rw [c43,BitVec.add_assoc];rfl
  have p44 := one (s:=z44) (k:=44) code (by decide) c44 h.live (dec44 (win os)) (op44_eq _ _)
  let z45 := op44 z44
  have c45 : z45.pc = base+180 := by change z44.pc+4 = _;rw [c44,BitVec.add_assoc];rfl
  have p45 := one (s:=z45) (k:=45) code (by decide) c45 h.live (dec45 (win os)) (op45_eq _ _)
  let z46 := op45 z45
  have c46 : z46.pc = base+184 := by change z45.pc+4 = _;rw [c45,BitVec.add_assoc];rfl
  change Path _ _ z41 [⟨base+164,4,[(.read,reg z41 19+16,8)]⟩] z42 at p41
  rw [conn] at p41
  have held : Held base s z46 done := ⟨h.data,h.live,h.stable,h.sp,h.conn,h.space,h.client,h.server⟩
  refine ⟨z46,p41.trans (p42.trans (p43.trans (p44.trans (p45)))),held,c46,?_,?_,rfl⟩
  · change (if ConditionHolds .EQ (AddWithCarry64 (z41.mem.read64 (reg z41 19+16)) (~~~0) true).2 then reg z46 21 else reg z46 22) = _
    rw [roleEq,eqRole,held.client,held.server]
    simp only [source,fromKey,side,Quic.InstallKeys.choose,decide_eq_true_eq]
    split <;> simp only [Quic.InitialDerive.Side.start,spot,plus] <;> rfl
  · change reg z46 20+320 = _
    rw [held.space];rfl

end Quic.InitialInstall.ARM64
