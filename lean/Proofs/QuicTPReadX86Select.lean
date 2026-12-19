import Proofs.QuicTPReadX86SelectSites
import Proofs.QuicTPReadDispatch

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint}

def selectFrom : Selector → Nat
  | .original => 445
  | .token => 454
  | .migration => 464
  | .preferred => 474
  | .initial => 484
  | .retry => 494

def selectBranch : Selector → Nat
  | .original => 448
  | .token => 458
  | .migration => 468
  | .preferred => 478
  | .initial => 488
  | .retry => 498

def selectNext : Selector → Nat
  | .original => 454
  | .token => 464
  | .migration => 474
  | .preferred => 484
  | .initial => 494
  | .retry => 504

def selectDest : Selector → Nat
  | .original => 881
  | .token => 965
  | .migration => 1064
  | .preferred => 1081
  | .initial => 1097
  | .retry => 1167

def selectDelta : Selector → Nat
  | .original => 427
  | .token => 501
  | .migration => 590
  | .preferred => 597
  | .initial => 603
  | .retry => 663

def selectLog (j : Selector) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (selectFrom j),selectBranch j - selectFrom j,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (selectBranch j),6,[]⟩]

theorem selectScope (j : Selector) (e : Loaded l a) : Scoped os.profile a.b (selectLog j a.b) :=
  .cons (e.geometry.observed (d := selectFrom j)
    (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess)
  (.cons (e.geometry.observed (d := selectBranch j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) .empty)

def compared (j : Selector) (s : Cpu) : Cpu :=
  match j with
  | .original => selectOp0 s
  | _ => {s with flags := Flags.sub .q s.regs.rcx (BitVec.ofNat 64 j.key) s.flags,rip := s.rip+4}

def selectedPC (j : Selector) (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+BitVec.ofNat 64 (selectDelta j))
  else {s with rip := s.rip+6}

theorem compareStep (j : Selector) (e : Loaded l a)
    (h : MarkedAt a s (selectFrom j) cur wire q id.val) :
    MarkedAt a (compared j s) (selectBranch j) cur wire q id.val ∧
      Path engine os.profile a.b (selectLog j a.b) s (selectedPC j (compared j s)) := by
  have pc : (compared j s).rip = a.b.entry + BitVec.ofNat 64 (selectBranch j) := by
    have start := h.pc
    cases j <;> simp only [compared,selectOp0,start,BitVec.add_assoc] <;> rfl
  have keep : MarkedAt a (compared j s) (selectBranch j) cur wire q id.val := by
    cases j <;> exact ⟨h.frame.sameMem rfl,h.live,pc,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩
  refine ⟨keep,?_⟩
  cases j with
  | original =>
    have steps := (selectOpStep0 e h.frame h.live h.pc).append
      (selectOpStep1 e keep.frame keep.live keep.pc)
    have a₀ := h.pc
    change (selectOp0 s).rip = _ at pc
    simpa [observe,a₀,pc,selectLog,selectFrom,selectBranch] using steps
  | token =>
    have steps := (selectOpStep2 e h.frame h.live h.pc).append
      (selectOpStep3 e keep.frame keep.live keep.pc)
    have a₀ := h.pc
    change (selectOp2 s).rip = _ at pc
    simpa [observe,a₀,pc,selectLog,selectFrom,selectBranch] using steps
  | migration =>
    have steps := (selectOpStep4 e h.frame h.live h.pc).append
      (selectOpStep5 e keep.frame keep.live keep.pc)
    have a₀ := h.pc
    change (selectOp4 s).rip = _ at pc
    simpa [observe,a₀,pc,selectLog,selectFrom,selectBranch] using steps
  | preferred =>
    have steps := (selectOpStep6 e h.frame h.live h.pc).append
      (selectOpStep7 e keep.frame keep.live keep.pc)
    have a₀ := h.pc
    change (selectOp6 s).rip = _ at pc
    simpa [observe,a₀,pc,selectLog,selectFrom,selectBranch] using steps
  | initial =>
    have steps := (selectOpStep8 e h.frame h.live h.pc).append
      (selectOpStep9 e keep.frame keep.live keep.pc)
    have a₀ := h.pc
    change (selectOp8 s).rip = _ at pc
    simpa [observe,a₀,pc,selectLog,selectFrom,selectBranch] using steps
  | retry =>
    have steps := (selectOpStep10 e h.frame h.live h.pc).append
      (selectOpStep11 e keep.frame keep.live keep.pc)
    have a₀ := h.pc
    change (selectOp10 s).rip = _ at pc
    simpa [observe,a₀,pc,selectLog,selectFrom,selectBranch] using steps

theorem comparedFlag (j : Selector) (s : Cpu) (key : s.regs.rcx = BitVec.ofNat 64 id.val) :
    Cc.e.eval (compared j s).flags = decide (id.val = j.key) := by
  have cmp (x y : Address) (f : Flags) : Cc.e.eval (Flags.sub .q x y f) = decide (x = y) := by
    have ne := different x y f
    change (!Cc.e.eval (Flags.sub .q x y f)) = _ at ne
    cases v : Cc.e.eval (Flags.sub .q x y f) <;> rw [v] at ne <;> simp_all
  have test : Cc.e.eval (selectOp0 s).flags = decide (id.val = Selector.original.key) := by
    have eq (v : Address) : Cc.e.eval (Flags.logic .q v s.undefBit.1 s.flags) = decide (v = 0) := by
      apply Bool.eq_iff_iff.mpr
      simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,
        Quic.Vget.X86_64.allOnes]
      try rfl
    change Cc.e.eval (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags) = _
    rw [eq,key]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Selector.compare id .original
  have regular :
      Cc.e.eval (Flags.sub .q s.regs.rcx (BitVec.ofNat 64 j.key) s.flags) = decide (id.val = j.key) := by
    rw [cmp,key]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Selector.compare]
  cases j
  · exact test
  all_goals exact regular


theorem selectCase (j : Selector) (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s (selectFrom j) cur wire q id.val) (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((selectLog j a.b).map Observation.step) s t ∧
      MarkedAt a t (if id.val = j.key then selectDest j else selectNext j) cur wire q id.val ∧
      Payload a t cur id n := by
  obtain ⟨keep,path⟩ := compareStep j e h
  have data : Payload a (compared j s) cur id n := by
    cases j <;> exact ⟨args.key,args.stored,args.len,args.finish⟩
  have run := Route.block (c := c) path (selectScope j e)
  unfold selectedPC at run
  rw [comparedFlag j s args.key] at run
  by_cases hit : id.val = j.key
  · simp only [decide_eq_true_eq,if_pos hit] at run ⊢
    have target : (compared j s).rip + 6 + BitVec.ofNat 64 (selectDelta j) =
        a.b.entry + BitVec.ofNat 64 (selectDest j) := by
      rw [keep.pc];simp only [BitVec.add_assoc];cases j <;> rfl
    have canon : canonical (a.b.entry + BitVec.ofNat 64 (selectDest j)) = true :=
      (e.executable _ (e.geometry.site (d := selectDest j) (by rw [size os];cases j <;> decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨keep.frame.sameMem rfl,keep.live,rfl,keep.sp,keep.conn,keep.cursor,keep.stop,
      keep.stage,keep.df,keep.ambient,keep.mem⟩,⟨data.key,data.stored,data.len,data.finish⟩⟩
  · simp only [decide_eq_true_eq,if_neg hit] at run ⊢
    have target : (compared j s).rip + 6 = a.b.entry + BitVec.ofNat 64 (selectNext j) := by
      rw [keep.pc,BitVec.add_assoc];cases j <;> rfl
    rw [target] at run
    exact ⟨_,run,⟨keep.frame.sameMem rfl,keep.live,rfl,keep.sp,keep.conn,keep.cursor,keep.stop,
      keep.stage,keep.df,keep.ambient,keep.mem⟩,⟨data.key,data.stored,data.len,data.finish⟩⟩

end Quic.TPRead.X86_64
