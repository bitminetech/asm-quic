import Proofs.QuicTPReadX86Bit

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

open Quic.V3.X86_64 (shiftedAmbient shiftedRunning shiftedMemory)
open Quic.HeapFree.X86_64 (ambient)

theorem LoopAt.seenWord {d : Nat} (e : Loaded l a) (h : LoopAt a s d cur wire q) :
    s.mem.readSize .q s.regs.rsp = mask q.seen := by
  have mem : (0,mask q.seen) ∈ limitSlots (stageOffset os.profile) q.limits ++
      (0,mask q.seen)::saved a.initial := List.mem_append_right _ List.mem_cons_self
  have access := (h.mem.words.aligned _ _ mem).1
  have value := h.mem.words.value _ _ mem
  rw [show cell os.profile a.b 0 = a.b.fp os.profile by simp [cell]] at access value
  rw [h.sp,read_word s.mem _ (subvalid e.geometry.scratch access),value]

theorem Payload.withRax {v : Address}
    (h : Payload a s cur id n) (same : t.mem = s.mem)
    (regs : t.regs = {s.regs with rax := v}) : Payload a t cur id n := by
  exact ⟨by rw [regs];exact h.key,by rw [same];exact h.stored,by rw [same];exact h.len,
    by rw [same];exact h.finish⟩

theorem checkDuplicate (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 423 cur wire q)
    (args : Payload a s cur id n) (known : id.val ≤ 16) :
    ∃ t, Route engine os.profile a.b c ((duplicateLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if id.val ∈ q.seen then 1441 else 441) cur wire q ∧
      Payload a t cur id n ∧ t.regs.rax = bit id.val := by
  let u := duplicateOp0 s
  let v := duplicateOp1 u
  let w := duplicateOp2 v
  have p1 : u.rip = a.b.entry + 428 := by
    change s.rip + 5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : v.rip = a.b.entry + 431 := by
    change u.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have p3 : w.rip = a.b.entry + 435 := by
    change v.rip + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have regs : v.regs = {s.regs with rax := bit id.val} := shiftedBit u known rfl args.key
  have ram : v.mem = s.mem := shiftedMemory u _ _ _ _ _
  have live : v.ms = none := (shiftedRunning u _ _ _ _ _).trans h.live
  have amb : ambient v = ambient a.initial := (shiftedAmbient u _ _ _ _ _).trans h.ambient
  have df : v.flags.df = false := (congrArg Prod.fst amb).trans (by
    have eq := congrArg Prod.fst h.ambient
    exact eq.symm.trans h.df)
  have sp : v.regs.rsp = a.b.fp os.profile := by rw [regs];exact h.sp
  have kept : LoopAt a v 431 cur wire q :=
    ⟨h.frame.sameMem ram,live,p2,sp,by rw [regs];exact h.conn,by rw [regs];exact h.cursor,
      by rw [regs];exact h.stop,by rw [regs];exact h.stage,df,amb,by rw [ram];exact h.mem⟩
  have payload : Payload a v cur id n := args.withRax ram regs
  have key : v.regs.rax = bit id.val := by rw [regs]
  have path : Path engine os.profile a.b (duplicateLog os.profile a.b) s (duplicateOp3 w) := by
    have steps := (duplicateOpStep0 e h.frame h.live h.pc).append
      ((duplicateOpStep1 (s := u) e (h.frame.sameMem rfl) h.live p1).append
      ((duplicateOpStep2 e kept.frame live p2).append
      (duplicateOpStep3 (s := w) e (kept.frame.sameMem rfl) live p3)))
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pc,p1,p2,p3,sp,cell,duplicateLog] using steps
  have cond : Cc.ne.eval w.flags = decide (id.val ∈ q.seen) := by
    change Cc.ne.eval (Flags.logic .q (v.mem.readSize .q v.regs.rsp &&& v.regs.rax) v.undefBit.1 v.flags) = _
    rw [kept.seenWord e,key,duplicateFlag id known]
  have run := Route.block (c := c) path (duplicateScope e)
  unfold duplicateOp3 at run
  rw [cond] at run
  by_cases dup : id.val ∈ q.seen
  · simp only [decide_eq_true_eq,if_pos dup] at run ⊢
    have target : w.rip + 6 + 1000 = a.b.entry + 1441 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨kept.frame.sameMem rfl,live,rfl,sp,kept.conn,kept.cursor,kept.stop,
      kept.stage,df,amb,kept.mem⟩,⟨payload.key,payload.stored,payload.len,payload.finish⟩,key⟩
  · simp only [decide_eq_true_eq,if_neg dup] at run ⊢
    have target : w.rip + 6 = a.b.entry + 441 := by rw [p3,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨kept.frame.sameMem rfl,live,rfl,sp,kept.conn,kept.cursor,kept.stop,
      kept.stage,df,amb,kept.mem⟩,⟨payload.key,payload.stored,payload.len,payload.finish⟩,key⟩

end Quic.TPRead.X86_64
