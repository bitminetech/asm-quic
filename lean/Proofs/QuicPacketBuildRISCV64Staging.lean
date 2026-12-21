import Proofs.QuicPacketBuildRISCV64PutSites
import Proofs.QuicPacketBuildPutStage

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

variable {j : VarField} {m : Bytes} {n : Address} {xs : List (Nat × Address)}
open Quic.Put24.Contract (Profile)

def stageRetryLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 230,fetchWidth (address b.entry 230) 230,[(.write,cell pr b 112,8)]⟩,
   ⟨address b.entry 232,fetchWidth (address b.entry 232) 232,[]⟩,
   ⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[(.write,cell pr b 120,8)]⟩,
   ⟨address b.entry 236,fetchWidth (address b.entry 236) 236,[(.write,cell pr b 144,8)]⟩,
   ⟨address b.entry 238,fetchWidth (address b.entry 238) 238,[]⟩,
   ⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[]⟩,
   ⟨address b.entry 242,fetchWidth (address b.entry 242) 242,[]⟩]

theorem stageRetryScope (e : Loaded l a) : Scoped .linuxRV a.b (stageRetryLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 230)
    (by change 230 + _ ≤ 520;have := (fw 230).2;omega) (fw 230).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (g.cellWrite (i := 112) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by change 232 + _ ≤ 520;have := (fw 232).2;omega) (fw 232).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 234)
    (by change 234 + _ ≤ 520;have := (fw 234).2;omega) (fw 234).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) (g.cellWrite (i := 120) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 236)
    (by change 236 + _ ≤ 520;have := (fw 236).2;omega) (fw 236).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) (g.cellWrite (i := 144) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 238)
    (by change 238 + _ ≤ 520;have := (fw 238).2;omega) (fw 238).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by change 240 + _ ≤ 520;have := (fw 240).2;omega) (fw 240).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 242)
    (by change 242 + _ ≤ 520;have := (fw 242).2;omega) (fw 242).1 noAccess) ?_
  exact .empty

theorem stageRetry (e : Loaded l a) (h : Active l a s 230 n)
    (bank : Installed .linuxRV a.b m (bytes a s) xs) (room : putRoom .linuxRV xs)
    {dst : Address} (dest : HasWord s 10 dst)
    (sprec : HasWord s 24 a.b.sprec) (token : HasWord s 23 (BitVec.ofNat 64 (retryCount a.b)))
    (num : HasWord s 11 (VarField.retry.number a.b).toBitVec) :
    ∃ t, Path engine .linuxRV a.b (stageRetryLog .linuxRV a.b) s t ∧
      BeforePut l a m n (putSaved .linuxRV dst xs) .retry t := by
  have g := e.geometry
  have p0 : At (a := a) l s 230 := h.atSite
  have h0 := h
  have slot0 := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 11) (by decide +kernel)
    (inst230 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) h0.sp num 112 rfl rfl slot0.1 slot0.1.2.1
  let u1 := storeStep l.actualEntry 230 s (a.physical (cell .linuxRV a.b 112)) 8 (((VarField.retry.number a.b).toBitVec : Address).setWidth (8*8))
  have mem0 := slot_store (off := 230) (w := (VarField.retry.number a.b).toBitVec) (s := s) e slot0
  change At (a := a) l u1 232 at p1
  have h1 : Active l a u1 232 n := h0.storeNext p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 230,fetchWidth (address l.actualEntry 230) 230,[(.write,reg s .x2+112,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h0.sp] at r0
  have dest1 : HasWord u1 10 dst := dest.storeKeep
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 12) (by decide +kernel)
    (inst232 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u2 := regStep l.actualEntry 232 u1 12 8
  have arg1 : HasWord u2 12 8 := word_set (validReg _ (by decide)) _
  change At (a := a) l u2 234 at p2
  have h2 : Active l a u2 234 n := h1.regNext p2 (by decide)
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 232,fetchWidth (address l.actualEntry 232) 232,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have dest2 : HasWord u2 10 dst := dest1.regKeep (by decide)
  have slot8 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 12) (by decide +kernel)
    (inst234 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 120) h2.sp arg1 120 rfl rfl slot8.1 slot8.1.2.1
  let u3 := storeStep l.actualEntry 234 u2 (a.physical (cell .linuxRV a.b 120)) 8 ((8 : Address).setWidth (8*8))
  have mem8 := slot_store (off := 234) (w := 8) (s := u2) e slot8
  change At (a := a) l u3 236 at p3
  have h3 : Active l a u3 236 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 234,fetchWidth (address l.actualEntry 234) 234,[(.write,reg u2 .x2+120,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 h2.sp] at r2
  have dest3 : HasWord u3 10 dst := dest2.storeKeep
  have slot32 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 10) (by decide +kernel)
    (inst236 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h3.sp dest3 144 rfl rfl slot32.1 slot32.1.2.1
  let u4 := storeStep l.actualEntry 236 u3 (a.physical (cell .linuxRV a.b 144)) 8 ((dst : Address).setWidth (8*8))
  have mem32 := slot_store (off := 236) (w := dst) (s := u3) e slot32
  change At (a := a) l u4 238 at p4
  have h4 : Active l a u4 238 n := h3.storeNext p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 236,fetchWidth (address l.actualEntry 236) 236,[(.write,reg u3 .x2+144,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 h3.sp] at r3
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 10) (by decide +kernel)
    (inst238 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 112 rfl
  let u5 := regStep l.actualEntry 238 u4 10 (cell .linuxRV a.b 112)
  have arg4 : HasWord u5 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  change At (a := a) l u5 240 at p5
  have h5 : Active l a u5 240 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 238,fetchWidth (address l.actualEntry 238) 238,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 11) (by decide +kernel)
    (inst240 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 120 rfl
  let u6 := regStep l.actualEntry 240 u5 11 (cell .linuxRV a.b 120)
  have arg5 : HasWord u6 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  change At (a := a) l u6 242 at p6
  have h6 : Active l a u6 242 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 240,fetchWidth (address l.actualEntry 240) 240,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 12) (by decide +kernel)
    (inst242 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 128 rfl
  let u7 := regStep l.actualEntry 242 u6 12 (cell .linuxRV a.b 128)
  have arg6 : HasWord u7 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  change At (a := a) l u7 244 at p7
  have h7 : Active l a u7 244 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 242,fetchWidth (address l.actualEntry 242) 242,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have bank' := bank.prepareValue (j := .retry) (dst := dst) g room mem0 mem8 mem32
  have keep : HasWord u6 10 (cell .linuxRV a.b 112) := arg4.regKeep (by decide)
  have sprec1 : HasWord u1 24 a.b.sprec := sprec.storeKeep
  have sprec2 : HasWord u2 24 a.b.sprec := sprec1.regKeep (by decide)
  have sprec3 : HasWord u3 24 a.b.sprec := sprec2.storeKeep
  have sprec4 : HasWord u4 24 a.b.sprec := sprec3.storeKeep
  have sprec5 : HasWord u5 24 a.b.sprec := sprec4.regKeep (by decide)
  have sprec6 : HasWord u6 24 a.b.sprec := sprec5.regKeep (by decide)
  have sprec7 : HasWord u7 24 a.b.sprec := sprec6.regKeep (by decide)
  have token1 : HasWord u1 23 (BitVec.ofNat 64 (retryCount a.b)) := token.storeKeep
  have token2 : HasWord u2 23 (BitVec.ofNat 64 (retryCount a.b)) := token1.regKeep (by decide)
  have token3 : HasWord u3 23 (BitVec.ofNat 64 (retryCount a.b)) := token2.storeKeep
  have token4 : HasWord u4 23 (BitVec.ofNat 64 (retryCount a.b)) := token3.storeKeep
  have token5 : HasWord u5 23 (BitVec.ofNat 64 (retryCount a.b)) := token4.regKeep (by decide)
  have token6 : HasWord u6 23 (BitVec.ofNat 64 (retryCount a.b)) := token5.regKeep (by decide)
  have token7 : HasWord u7 23 (BitVec.ofNat 64 (retryCount a.b)) := token6.regKeep (by decide)
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    h7,bank',List.mem_cons_of_mem _ (.head _),room.fresh dst,
    keep.regKeep (by decide),arg5.regKeep (by decide),arg6,sprec7,token7⟩

end Quic.PacketBuild.RISCV64
