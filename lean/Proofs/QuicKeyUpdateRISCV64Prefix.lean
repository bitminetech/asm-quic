import Proofs.QuicKeyUpdateRISCV64Launch
import Proofs.QuicKeyUpdateRISCV64Save
import Proofs.QuicKeyUpdateRISCV64Promote
import Proofs.QuicKeyUpdateRISCV64Seal
import Proofs.QuicKeyUpdateRISCV64Exit
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


open Quic.Copy.RISCV64 (ObservedReplay)

def firstLog (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++ saveLog base s

def promoteLog (base : Address) (s : RAMMachine) := savedLog base s ++ moveLog base s
def startLog (base : Address) (s : RAMMachine) := movedLog base s ++ launchLog base
def repeatLog (base : Address) (s : RAMMachine) := againLog base s ++ launchLog base

def Prefix (p : Placement) (base : Address) (s t : RAMMachine) :=
  ∃ a b c d, Path base s (firstLog base s) a ∧
    ObservedReplay a (copyLog base s (conn s+1608) 1944 48) b ∧
    Path base b (promoteLog base s) c ∧
    ObservedReplay c (copyLog base s (conn s+1896) 1608 48) d ∧
    Path base d (startLog base s) t ∧
    Copied (bottom s) 1984 (pointers base s) (conn s+1608) 1944 48 (view p s).byteAt (view p b).byteAt ∧
    Copied (bottom s) 1984 (pointers base s) (conn s+1896) 1608 48 (view p b).byteAt (view p t).byteAt

theorem sameBytes (p : Placement) (m : u.mem = t.mem) : (view p u).byteAt = (view p t).byteAt := by
  unfold view;rw [m]

theorem prepare (e : Entry p base s perm) (g : Grants p base s perm) :
    ∃ t, Prefix p base s t ∧ Launched p base s t .client := by
  obtain ⟨r,enter,push⟩ := pushAll e (Nat.le_refl 13)
  obtain ⟨resident,before⟩ := initial e push
  have al := alignedPair (ptrAligned e (i:=1944) (by decide) (by decide))
    (ptrAligned e (i:=1608) (by decide) (by decide))
  obtain ⟨a,setup,ready,block,stable⟩ := savePath e resident push.pos al
  obtain ⟨b,save,first⟩ := copyCall e g ready (.inl ⟨rfl,rfl,rfl,rfl⟩) al
  have x19 : HasWord b 19 (conn s+1336) := (first.regs 4 (by decide)).trans block
  obtain ⟨w,exit,m1,h1,pos1,block1⟩ := savedPath e first.toResident ⟨first.pc,first.frame⟩ x19
  have al' := alignedPair (ptrAligned e (i:=1608) (by decide) (by decide))
    (ptrAligned e (i:=1896) (by decide) (by decide))
  obtain ⟨c,issue,moving,block2,stable2⟩ := movePath e h1 pos1 block1 al'
  obtain ⟨d,move,second⟩ := copyCall e g moving (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩)) al'
  have y19 : HasWord d 19 (conn s+1336) := (second.regs 4 (by decide)).trans block2
  obtain ⟨z,leave,m2,h2,pos2,block3,idx⟩ := movedPath e second.toResident ⟨second.pc,second.frame⟩ y19
  obtain ⟨t,call,m3,launched⟩ := launchPath (d:=.client) e h2 pos2 block3 idx
  rw [sameBytes p m1] at stable2
  refine ⟨t,⟨a,b,c,d,enter.trans setup,save,exit.trans issue,move,leave.trans call,
    first.copied.before (before.trans stable) (e.inputs.span (i:=1608) (k:=48) (by decide) (by decide)),?_⟩,launched⟩
  rw [sameBytes p (m3.trans m2)]
  exact second.copied.before stable2 (e.inputs.span (i:=1896) (k:=48) (by decide) (by decide))

structure Sealed (p : Placement) (base : Address) (s t u : RAMMachine) (d : Side) : Prop
    extends Resident p base s u where
  pos : At p base s u 264
  block : HasWord u 19 (conn s+1336)
  idx : HasWord u 20 (index d)
  copy : Copied (bottom s) 1984 (pointers base s) (tmp s) d.slot 32 (view p t).byteAt (view p u).byteAt

theorem commitSecret {d : Side} (e : Entry p base s perm) (g : Grants p base s perm)
    (r : Launched p base s t d) (a : AfterExpand p base s t u d 236) :
    ∃ v w, Path base u (sealLog base s) v ∧
      ObservedReplay v (copyLog base s (tmp s) d.slot 32) w ∧ Sealed p base s u w d := by
  obtain ⟨h,pos,_,regs⟩ := a
  have src : tmp s &&& 7#64 = 0 := mask _ (workAligned e (i:=14) (by decide))
  have al := alignedPair (ptrAligned e (i:=d.slot) (by cases d <;> decide) (by cases d <;> decide)) src
  have dst : HasWord u 21 (field (pointers base s) d.slot) := (regs 6 (by decide)).trans r.dst
  obtain ⟨v,issue,ready,stable,secret,readyBlock,readyIndex⟩ := sealPath e h pos dst al
  obtain ⟨w,path,done⟩ := copyCall e g ready (.inr (.inr ⟨rfl,by cases d <;> simp [Side.slot],rfl,rfl⟩)) al
  refine ⟨v,w,issue,path,done.toResident,⟨done.pc,done.frame⟩,?_,?_,
    ⟨done.copied.data.trans secret,done.copied.frame.before stable⟩⟩
  · have x19 : HasWord u 19 (conn s+1336) := (regs 4 (by decide)).trans r.block
    exact (done.regs 4 (by decide)).trans (readyBlock x19)
  · have x20 : HasWord u 20 (index d) := (regs 5 (by decide)).trans r.idx
    exact (done.regs 5 (by decide)).trans (readyIndex x20)

theorem again (e : Entry p base s perm) (r : Sealed p base s t u .client) :
    ∃ v, Path base u (repeatLog base s) v ∧ Launched p base s v .server ∧
      Copied (bottom s) 1984 (pointers base s) (tmp s) 1832 32 (view p t).byteAt (view p v).byteAt := by
  obtain ⟨x,step,m1,h,pos,block,idx⟩ := againPath e r.toResident r.pos r.block r.idx
  obtain ⟨v,path,m2,ready⟩ := launchPath (d:=.server) e h pos block idx
  refine ⟨v,step.trans path,ready,?_⟩
  rw [sameBytes p (m2.trans m1)]
  exact r.copy

#print axioms prepare
#print axioms commitSecret

end Quic.KeyUpdate.RISCV64
