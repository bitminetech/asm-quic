import Proofs.QuicTPReadX86LimitSites
import Proofs.QuicTPReadLimit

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
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

structure Scalar (a : Invocation os) (s : Cpu) (key : Nat) (last : Address) (n : Varint) : Prop where
  args : IntegerArgs a s key last
  tag : s.regs.rcx = BitVec.ofNat 64 key
  value : s.regs.rdx = (BitVec.ofNat 64 n.val)

def limitFrom : LimitTest → Nat
  | .idle => 640
  | .udp => 655
  | .maxData => 683
  | .localStream => 698
  | .remoteStream => 713
  | .streams => 728
  | .uniStreams => 762
  | .exponent => 792
  | .delay => 817
  | .cidLimit => 852

def limitBranch : LimitTest → Nat
  | .idle => 644
  | .udp => 659
  | .maxData => 687
  | .localStream => 702
  | .remoteStream => 717
  | .streams => 732
  | .uniStreams => 766
  | .exponent => 796
  | .delay => 821
  | .cidLimit => 856

def limitHit : LimitTest → Nat
  | .idle => 646
  | .udp => 661
  | .maxData => 689
  | .localStream => 704
  | .remoteStream => 719
  | .streams => 734
  | .uniStreams => 768
  | .exponent => 798
  | .delay => 823
  | .cidLimit => 862

def limitNext : LimitTest → Nat
  | .idle => 655
  | .udp => 683
  | .maxData => 698
  | .localStream => 713
  | .remoteStream => 728
  | .streams => 762
  | .uniStreams => 792
  | .exponent => 817
  | .delay => 852
  | .cidLimit => 1308

def limitDelta : LimitTest → Nat
  | .idle => 9
  | .udp => 22
  | .maxData => 9
  | .localStream => 9
  | .remoteStream => 9
  | .streams => 28
  | .uniStreams => 24
  | .exponent => 19
  | .delay => 29
  | .cidLimit => 446

def branchWidth : LimitTest → Nat
  | .idle => 2
  | .udp => 2
  | .maxData => 2
  | .localStream => 2
  | .remoteStream => 2
  | .streams => 2
  | .uniStreams => 2
  | .exponent => 2
  | .delay => 2
  | .cidLimit => 6

def limitLog (j : LimitTest) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (limitFrom j),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (limitBranch j),branchWidth j,[]⟩]

theorem limitScope (j : LimitTest) (e : Loaded l a) : Scoped os.profile a.b (limitLog j a.b) :=
  .cons (e.geometry.observed (d := limitFrom j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess)
  (.cons (e.geometry.observed (d := limitBranch j)
    (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) .empty)

def limitCmp (j : LimitTest) (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx (BitVec.ofNat 64 j.key) s.flags,rip := s.rip+4}

def limitJump (j : LimitTest) (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then
    s.setRipChecked (s.rip + BitVec.ofNat 64 (branchWidth j) + BitVec.ofNat 64 (limitDelta j))
  else {s with rip := s.rip + BitVec.ofNat 64 (branchWidth j)}

theorem limitSteps (j : LimitTest) (e : Loaded l a)
    (h : LoopAt a s (limitFrom j) cur wire q) :
    Path engine os.profile a.b (limitLog j a.b) s (limitJump j (limitCmp j s)) := by
  have pc : (limitCmp j s).rip = a.b.entry + BitVec.ofNat 64 (limitBranch j) := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];cases j <;> rfl
  cases j with
  | idle =>
    have steps := (limitOpStep0 e h.frame h.live h.pc).append
      (limitOpStep1 (s := limitOp0 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp0 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps
  | udp =>
    have steps := (limitOpStep2 e h.frame h.live h.pc).append
      (limitOpStep3 (s := limitOp2 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp2 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps
  | maxData =>
    have steps := (limitOpStep4 e h.frame h.live h.pc).append
      (limitOpStep5 (s := limitOp4 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp4 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps
  | localStream =>
    have steps := (limitOpStep6 e h.frame h.live h.pc).append
      (limitOpStep7 (s := limitOp6 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp6 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps
  | remoteStream =>
    have steps := (limitOpStep8 e h.frame h.live h.pc).append
      (limitOpStep9 (s := limitOp8 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp8 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps
  | streams =>
    have steps := (limitOpStep10 e h.frame h.live h.pc).append
      (limitOpStep11 (s := limitOp10 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp10 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps
  | uniStreams =>
    have steps := (limitOpStep12 e h.frame h.live h.pc).append
      (limitOpStep13 (s := limitOp12 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp12 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps
  | exponent =>
    have steps := (limitOpStep14 e h.frame h.live h.pc).append
      (limitOpStep15 (s := limitOp14 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp14 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps
  | delay =>
    have steps := (limitOpStep16 e h.frame h.live h.pc).append
      (limitOpStep17 (s := limitOp16 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp16 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps
  | cidLimit =>
    have steps := (limitOpStep18 e h.frame h.live h.pc).append
      (limitOpStep19 (s := limitOp18 s) e (h.frame.sameMem rfl) h.live pc)
    change (limitOp18 s).rip = _ at pc
    simpa [observe,h.pc,pc,limitLog,limitFrom,limitBranch,branchWidth] using steps

theorem limitCase (j : LimitTest) (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s (limitFrom j) cur wire q)
    (data : Scalar a s key last n) (known : key ≤ 16) :
    ∃ t, Route engine os.profile a.b c ((limitLog j a.b).map Observation.step) s t ∧
      LoopAt a t (if key ≠ j.key then limitNext j else limitHit j) cur wire q ∧
      Scalar a t key last n := by
  let u := limitCmp j s
  have pc : u.rip = a.b.entry + BitVec.ofNat 64 (limitBranch j) := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];cases j <;> rfl
  have run := Route.block (c := c) (limitSteps j e h) (limitScope j e)
  have cond : Cc.ne.eval u.flags = decide (key ≠ j.key) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rcx (BitVec.ofNat 64 j.key) s.flags) = _
    rw [different,data.tag]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact j.compare known
  change Route engine os.profile a.b c _ s (limitJump j u) at run
  unfold limitJump at run
  rw [cond] at run
  by_cases miss : key ≠ j.key
  · simp only [decide_eq_true_eq,if_pos miss] at run ⊢
    have target : u.rip + BitVec.ofNat 64 (branchWidth j) + BitVec.ofNat 64 (limitDelta j) =
        a.b.entry + BitVec.ofNat 64 (limitNext j) := by
      rw [pc];simp only [BitVec.add_assoc];cases j <;> rfl
    have canon : canonical (a.b.entry + BitVec.ofNat 64 (limitNext j)) = true :=
      (e.executable _ (e.geometry.site (d := limitNext j) (by rw [size os];cases j <;> decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩,
      ⟨⟨data.args.tag,data.args.finish⟩,data.tag,data.value⟩⟩
  · simp only [decide_eq_true_eq,if_neg miss] at run ⊢
    have target : u.rip + BitVec.ofNat 64 (branchWidth j) =
        a.b.entry + BitVec.ofNat 64 (limitHit j) := by
      rw [pc];simp only [BitVec.add_assoc];cases j <;> rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩,
      ⟨⟨data.args.tag,data.args.finish⟩,data.tag,data.value⟩⟩

end Quic.TPRead.X86_64
