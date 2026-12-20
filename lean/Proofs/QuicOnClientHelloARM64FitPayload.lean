import Proofs.QuicOnClientHelloARM64PayloadSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Arm64

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {xs : Wire} {tag n : Nat}

def payloadFitLog (b : Buffers) : List Event :=
  [⟨b.entry+836,4,[]⟩,
   ⟨b.entry+840,4,[]⟩,
   ⟨b.entry+844,4,[]⟩]

theorem payloadFitScope (e : Loaded l a) : Scoped os.profile a.b (payloadFitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 836)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 840)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 844)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fitPayload (e : Loaded l a) (c : Children Arm64.State)
    (h : ValueAt a s 836 cur xs q mark n) (key : TagAt a s tag) :
    ∃ t, Route engine os.profile a.b c ((payloadFitLog a.b).map Observation.step) s t ∧
      ValueAt a t (if xs.length < n then 1972 else 848) cur xs q mark n ∧
      TagAt a t tag := by
  have g := h.scan
  have f := g.exit
  have count : (BitVec.ofNat 64 n).toNat = n := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have p0 : s.pc = a.b.entry + 836 := f.pc
  have r0 := at_inst836 (s := s) e f.frame f.live p0
  let u1 := inst836 s
  have p1 : u1.pc = a.b.entry + 840 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst840 (s := u1) e f.frame f.live p1
  let u2 := inst840 u1
  have p2 : u2.pc = a.b.entry + 844 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst844 (s := u2) e f.frame f.live p2
  have path : Path engine os.profile a.b (payloadFitLog a.b) s (inst844 u2) := by
    exact r0.append (r1.append (r2))
  have flag : ConditionHolds .HI u2.pstate = decide (xs.length < n) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 1) (~~~(reg s 22-reg s 0)) true).2 = _
    rw [unsignedHi,g.limit,h.next,h.value,h.input.remaining,count]
  have run := Route.block (c := c) path (payloadFitScope e)
  rw [inst844,flag] at run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : u2.pc + 1128 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.value,h.bound⟩,key⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 848 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.value,h.bound⟩,key⟩

end Quic.OnClientHello.ARM64
