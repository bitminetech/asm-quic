import Proofs.QuicMaybeKeyUpdateARM64Ready

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 450000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

def configLog (base st : Address) : List Event :=
  [⟨base+64,4,[(.read,st+200,8)]⟩,⟨base+68,4,[]⟩,⟨base+72,4,[]⟩,⟨base+76,4,[]⟩,
   ⟨base+80,4,[]⟩,⟨base+84,4,[]⟩,⟨base+88,4,[]⟩]

theorem selectThreshold (s : State) (fixed : reg s 11 = 1000000) :
    reg (op22 (op21 s)) 10 = threshold (reg s 10) := by
  change (if ConditionHolds .EQ (AddWithCarry64 (reg s 10) (~~~0#64) true).2
    then reg s 11 else reg s 10) = _
  rw [equalFlag,fixed]
  simp [threshold]

theorem configStep (e : Entry base s) (r : Ready base s t 16) :
    ∃ out, Path base t (configLog base (reg s 27)) out ∧ Ready base s out 23 ∧
      reg out 10 = threshold (control s).configured := by
  have code := r.image e
  have grant : t.mem.canRead (reg t 27+200) 8 = true := by
    rw [r.st];exact (r.keep e).readable _ _ e.readConfig
  let v16 := t
  have pc16 : v16.pc = base+64 := r.pc
  have p16 := one (s:=v16) (k:=16) code (by decide) pc16 r.live dec16 (op16_eq _ _ grant)
  let v17 := op16 v16
  have pc17 : v17.pc = base+68 := by change v16.pc+4 = _;rw [pc16,BitVec.add_assoc];rfl
  have p17 := one (s:=v17) (k:=17) code (by decide) pc17 r.live dec17 (op17_eq _ _)
  let v18 := op17 v17
  have pc18 : v18.pc = base+72 := by change v17.pc+4 = _;rw [pc17,BitVec.add_assoc];rfl
  have p18 := one (s:=v18) (k:=18) code (by decide) pc18 r.live dec18 (op18_eq _ _)
  let v19 := op18 v18
  have pc19 : v19.pc = base+76 := by change v18.pc+4 = _;rw [pc18,BitVec.add_assoc];rfl
  have p19 := one (s:=v19) (k:=19) code (by decide) pc19 r.live dec19 (op19_eq _ _)
  let v20 := op19 v19
  have pc20 : v20.pc = base+80 := by change v19.pc+4 = _;rw [pc19,BitVec.add_assoc];rfl
  have p20 := one (s:=v20) (k:=20) code (by decide) pc20 r.live dec20 (op20_eq _ _)
  let v21 := op20 v20
  have pc21 : v21.pc = base+84 := by change v20.pc+4 = _;rw [pc20,BitVec.add_assoc];rfl
  have p21 := one (s:=v21) (k:=21) code (by decide) pc21 r.live dec21 (op21_eq _ _)
  let v22 := op21 v21
  have pc22 : v22.pc = base+88 := by change v21.pc+4 = _;rw [pc21,BitVec.add_assoc];rfl
  have p22 := one (s:=v22) (k:=22) code (by decide) pc22 r.live dec22 (op22_eq _ _)
  let v23 := op22 v22
  have pc23 : v23.pc = base+92 := by change v22.pc+4 = _;rw [pc22,BitVec.add_assoc];rfl
  change Path base t [⟨base+64,4,[(.read,reg t 27+200,8)]⟩] v17 at p16
  rw [r.st] at p16
  refine ⟨v23,p16.trans (p17.trans (p18.trans (p19.trans (p20.trans (p21.trans p22))))),
    ⟨pc23,r.live,r.sp,r.conn,r.st,r.mem⟩,?_⟩
  have cfg : reg v21 10 = (control s).configured := by
    change (t.mem.read64 (reg t 27+200)).setWidth 64 = _
    rw [BitVec.setWidth_eq,r.st,r.mem,wordRead]
    change Quic.CrxTouches.Registered.read64 (saves s 6).read8 (reg s 27+200) =
      Quic.CrxTouches.Registered.read64 s.mem.read8 (reg s 27+200)
    apply Quic.InstallKeys.wordSame
    intro i hi
    exact prefixOutside e _ ((Quic.DeriveKeys.slice (i:=200) (k:=8) e.layout.state
      (by decide) (by decide) (Nat.le_refl _)).away hi)
  have m18 : reg v18 11 = 16960 := rfl
  have m19 : reg v19 11 = 1000000 := by
    change ((reg v18 11 &&& ~~~(65535#64 <<< 16)) ||| (15#64 <<< 16)) = _
    rw [m18];decide
  have m20 : reg v20 11 = 1000000 := by
    change (reg v19 11 &&& ~~~(65535#64 <<< 32)) = _
    rw [m19];decide
  have defaultVal : reg v21 11 = 1000000 := by
    change (reg v20 11 &&& ~~~(65535#64 <<< 48)) = _
    rw [m20];decide
  exact (selectThreshold v21 defaultVal).trans (congrArg threshold cfg)

end Quic.MaybeKeyUpdate.ARM64
