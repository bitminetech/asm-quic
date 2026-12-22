import Proofs.QuicSendVNRISCV64Dest
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

def versionLog (base : Address) (l : Layout) :=
  let a := cursor l (71+l.s+l.d)
  [touch base 386 true a 1,touch base 390 true (a+1) 1,touch base 394 true (a+2) 1,
    quiet base 398,touch base 400 true (a+3) 1]

theorem version (e : Entry p base s perm) (a386 : At p base s t 386)
    (f386 : Packet p s t (7+(data p s).s+(data p s).d)
        (withIDs (data p s) (view p s).byteAt (nonce p s)))
    (d386 : HasWord t 10 (cursor (data p s) (71+(data p s).s+(data p s).d))) :
    ∃ u, Path base t (versionLog base (data p s)) u ∧ Written p base s u ∧
      Effect (view p s).byteAt (view p u).byteAt (rd p s) (rd p u) (pointers s) (stackFree s) := by
  obtain ⟨p386,a390,f390⟩ := f386.byte a386 e d386 (zero _)
    (.inr (valid 10 (by decide))) (.inl rfl) 0 site386
    (by exact (addOffset (data p s).slot (71+(data p s).s+(data p s).d) 0).trans (congrArg (offset (data p s).slot) (by omega)))
    (by unfold packetSize;omega) 0 rfl
  rw [obs386 base d386] at p386
  have d390 := storedReg a390 d386
  obtain ⟨p390,a394,f394⟩ := f390.byte a390 e d390 (zero _)
    (.inr (valid 10 (by decide))) (.inl rfl) 1 site390
    (by exact (addOffset (data p s).slot (71+(data p s).s+(data p s).d) 1).trans (congrArg (offset (data p s).slot) (by omega)))
    (by unfold packetSize;omega) 0 rfl
  rw [obs390 base d390] at p390
  have d394 := storedReg a394 d390
  obtain ⟨p394,a398,f398⟩ := f394.byte a394 e d394 (zero _)
    (.inr (valid 10 (by decide))) (.inl rfl) 2 site394
    (by exact (addOffset (data p s).slot (71+(data p s).s+(data p s).d) 2).trans (congrArg (offset (data p s).slot) (by omega)))
    (by unfold packetSize;omega) 0 rfl
  rw [obs394 base d394] at p394
  have d398 := storedReg a398 d394
  obtain ⟨p398,a400⟩ := a398.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 1 site398
  have f400 := packetSet a400 f398 (by decide)
  have d400 := carried a400 d398 (by decide)
  obtain ⟨p400,a404,f404⟩ := f400.byte a400 e d400 (written a400 (by decide))
    (.inr (valid 10 (by decide))) (.inr (valid 5 (by decide))) 3 site400
    (by exact (addOffset (data p s).slot (71+(data p s).s+(data p s).d) 3).trans (congrArg (offset (data p s).slot) (by omega)))
    (by unfold packetSize;omega) 1 rfl
  rw [obs400 base d400] at p400
  refine ⟨_,p386.trans (p390.trans (p394.trans (p398.trans p400))),
    ⟨a404,f404.held.sp,f404.held.slots⟩,?_⟩
  have done := f404.filled
  simp only [List.append_assoc,List.cons_append,List.nil_append] at done
  exact finishPacket e.geometry f404.slot f404.reserved (endian _ _) rfl done

def finishLog (base sp : Address) (l : Layout) (ptr : Pointers) :=
  leadLog base l ++ (sourceLog base sp l ptr ++ (destLog base sp l ptr ++
    (versionLog base l ++ restoreLog base sp)))

theorem finish (e : Entry p base s perm) (h : Back p base s t) :
    ∃ u, Path base t (finishLog base (stack s) (data p s) (pointers s)) u ∧ Exit p s u := by
  obtain ⟨a,l,pa,f,d⟩ := leading e h
  obtain ⟨b,x,p',g,d'⟩ := source e pa f d
  obtain ⟨c,y,p'',j,d''⟩ := destination e p' g d'
  obtain ⟨w,z,r,eff⟩ := version e p'' j d''
  obtain ⟨u,m,pc,sp,nv,mem,frame⟩ := restorePath e r
  refine ⟨u,l.trans (x.trans (y.trans (z.trans m))),pc,sp,nv,frame,?_⟩
  unfold rd
  have eq : view p u = view p w := by unfold view;rw [mem]
  rw [eq]
  exact eff

#print axioms version
#print axioms finish
end Quic.SendVN.RISCV64
