import Proofs.QuicPacketBuildRISCV64FieldMove

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : VarField}


variable {i off : Nat}

open Quic.StreamFrame.Registered (Placed)
variable {base : Bytes} {n : Nat}

def walkStep (b : Buffers) (k : VarField) (off i : Nat) : List Event :=
  [⟨address b.entry (putBegin k + 54),fetchWidth (address b.entry (putBegin k + 54)) (putBegin k + 54),[]⟩] ++
    (singleLog b k (fieldDest b off i) (fieldSource .linuxRV b k i) ++ byteAdvanceLog b k)

def walkLog (b : Buffers) (k : VarField) (off i : Nat) : Nat → List Event
  | 0 => [⟨address b.entry (putBegin k + 54),fetchWidth (address b.entry (putBegin k + 54)) (putBegin k + 54),[]⟩]
  | n+1 => walkStep b k off i ++ walkLog b k off (i+1) n

theorem endTest (e : Loaded l a) (p : At (a := a) l t (putBegin k + 54))
    (z : HasWord t 12 0) :
    ∃ u, Runs a (walkLog a.b k off i 0) t u ∧
      At (a := a) l u (putBegin k + 72) ∧ Steady t u ∧ bytes a u = bytes a t ∧
      ∀ d, HasWord t 10 d → HasWord u 10 d := by
  have cut := one_branch e p (lhs := 12) (rhs := 0) (moveSite54 k).1 (decodeMove54 e p) .eq 18 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) z rfl (moveEnc54 k) (moveTo54 k _) (moveEven54 k)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_true,if_true] at cut
  obtain ⟨r,q⟩ := cut
  rw [atMove54] at r
  have log := show walkLog a.b k off i 0 = [⟨address l.actualEntry (putBegin k + 54),fetchWidth (address l.actualEntry (putBegin k + 54)) (putBegin k + 54),[]⟩] by
    rw [walkLog,e.located.entry]
  rw [log]
  exact ⟨_,r,q,(Steady.refl t).jump,jumpMem _ _ _ _ _,fun _ h => h.jump⟩

structure Moving (l : Load .linuxRV) (a : Invocation) (base : Bytes) (off : Nat)
    (k : VarField) (s : RAMMachine) (i n : Nat) : Prop where
  pc : At (a := a) l s (putBegin k+54)
  data : Copying .linuxRV a.b off k base (bytes a s) i
  args : Three s (fieldDest a.b off i) (fieldSource .linuxRV a.b k i) (BitVec.ofNat 64 n)
  remaining : i+n = (k.encoded a.b).length

theorem iteration (e : Loaded l a) (h : Moving l a base off k s i (n+1)) :
    ∃ t, Runs a (walkStep a.b k off i) s t ∧ Moving l a base off k t (i+1) n ∧ Steady s t := by
  have g := e.geometry
  have eq := h.remaining
  have hit : i < (k.encoded a.b).length := by omega
  have nz : BitVec.ofNat 64 (n+1) ≠ 0 := fun bad => Nat.succ_ne_zero n ((remainingZero eq).mp bad)
  obtain ⟨u,r0,p0,q0,f0,m0⟩ := gate e h.pc h.args nz
  have read : (a.b.stack .linuxRV).Contains (fieldSource .linuxRV a.b k i) :=
    submem (g.fieldRead hit) (by simp [Region.Contains])
  have ok : canWrite a.b (fieldDest a.b off i) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (.inl (g.fieldWrite h.data.reach hit)))⟩
  obtain ⟨w,r1,p1,q1,f1,write⟩ := single e p0 q0 read ok
  obtain ⟨z,r2,p2,q2,f2,m2⟩ := byteAdvance e p1 q1
  refine ⟨z,r0.append (r1.append r2),⟨p2,?_,?_,by omega⟩,(f0.chain f1).chain f2⟩
  · rw [m2]
    rw [m0] at write
    exact h.data.next g hit write
  · rw [destNext,sourceNext,stepRemaining] at q2
    exact q2

theorem walk (e : Loaded l a) (n : Nat) (h : Moving l a base off k s i n) :
    ∃ t, Runs a (walkLog a.b k off i n) s t ∧ At (a := a) l t (putBegin k + 72) ∧
      Placed base (bytes a t) (a.b.atByte off) (k.encoded a.b) ∧
      HasWord t 10 (a.b.atByte (off + (k.encoded a.b).length)) ∧ Steady s t := by
  induction n generalizing i s with
  | zero =>
    have done : i = (k.encoded a.b).length := h.remaining
    obtain ⟨t,path,p,st,mem,dest⟩ := endTest (off := off) (i := i) e h.pc h.args.left
    refine ⟨t,path,p,?_,?_,st⟩
    · rw [mem];exact h.data.finish done
    · rw [← done];exact dest _ h.args.dst
  | succ n ih =>
    obtain ⟨u,r,m,steady⟩ := iteration e h
    obtain ⟨t,z,p,mem,dest,endRegs⟩ := ih m
    exact ⟨t,r.append z,p,mem,dest,steady.chain endRegs⟩

end Quic.PacketBuild.RISCV64
