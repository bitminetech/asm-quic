import Proofs.QuicPacketBuildRISCV64Staging

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

def saveTokenLog (b : Buffers) : List Event :=
  [⟨address b.entry 228,fetchWidth (address b.entry 228) 228,[]⟩]

theorem saveTokenScope (e : Loaded l a) : Scoped .linuxRV a.b (saveTokenLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 228)
    (by change 228 + _ ≤ 520;have := (fw 228).2;omega) (fw 228).1 noAccess) ?_
  exact .empty

def tokenSlots (a : Invocation) := kept a

theorem tokenRoom (a : Invocation) : putRoom .linuxRV (tokenSlots a) := by
  simp [putRoom,tokenSlots,kept,dataSlots,saved,bodyStart] <;> omega

structure SavedToken (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Prop where
  active : Active l a s 230 a.b.cursor
  placed : Prefix .linuxRV a.b (bytes a a.initial) (bytes a s) (tokenSlots a)
    (longBytes a.b (bytes a a.initial))
  dst : HasWord s 10 (longCursor a.b)
  num : HasWord s 11 (VarField.retry.number a.b).toBitVec
  sprec : HasWord s 24 a.b.sprec
  token : HasWord s 23 (BitVec.ofNat 64 (retryCount a.b))

theorem saveToken (e : Loaded l a) (c : Positioned l a s 228)
    (ok : retryCount a.b ≤ retryBudget a.b)
    (count : HasWord s 11 (BitVec.ofNat 64 (retryCount a.b)))
    (dst : HasWord s 10 (longCursor a.b)) :
    ∃ t, Path engine .linuxRV a.b (saveTokenLog a.b) s t ∧ SavedToken l a t := by
  have g := e.geometry
  have h := c.active
  have num : HasWord s 11 (VarField.retry.number a.b).toBitVec := by
    rw [VarField.exactNumber ok]
    exact count
  have p := h.atSite
  obtain ⟨run,atNext⟩ := one_add e p (lhs := 0) (rhs := 11) (dst := 23) (by decide +kernel)
    (inst228 s (e.controls _ p.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl count rfl
  rw [show (0 : Address)+BitVec.ofNat 64 (retryCount a.b) = BitVec.ofNat 64 (retryCount a.b) by simp] at run atNext
  rw [saveTokenLog,e.located.entry]
  exact ⟨_,run.path,h.regNext atNext (by decide),c.placed,dst.regKeep (by decide),num.regKeep (by decide),
    c.sprec.regKeep (by decide),word_set (validReg _ (by decide)) _⟩

def encodedSlots (a : Invocation) := putSaved .linuxRV (longCursor a.b) (tokenSlots a)

structure SizeReady (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : Prop where
  active : Active l a t 248 a.b.cursor
  placed : Prefix .linuxRV a.b (bytes a a.initial) (bytes a t) (encodedSlots a)
    (longBytes a.b (bytes a a.initial))
  current : Encoded .linuxRV a.b .retry (bytes a t)
  zero : HasWord t 10 0
  sprec : HasWord t 24 a.b.sprec
  token : HasWord t 23 (BitVec.ofNat 64 (retryCount a.b))

noncomputable def encodeLog (α : Type) (a : Invocation) :=
  (stageRetryLog .linuxRV a.b).map Observation.step ++ fieldLog α a.b a.calls .retry

theorem encodeToken (e : Loaded l a) (z : PutImage a) (rest : Children RAMMachine)
    (c : SavedToken l a s) :
    ∃ t, Route engine .linuxRV a.b (varintChildren a z rest) (encodeLog rest.Log a) s t ∧
      SizeReady l a t := by
  obtain ⟨m,put,bank⟩ := c.placed.written
  obtain ⟨u,path,step⟩ := stageRetry e c.active bank (tokenRoom a) c.dst c.sprec c.token c.num
  obtain ⟨t,ran,post⟩ := throughPut e z rest step
  exact ⟨t,Route.append (.block path (stageRetryScope e)) ran,
    post.active,⟨c.placed.fit,m,put,post.slots⟩,post.current,post.zero,post.sprec,post.token⟩

end Quic.PacketBuild.RISCV64
