import Proofs.QuicOnClientHelloX86SizedKey

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def relativeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2382,5,[(.read,cell p b 8,8),(.write,cell p b 8,8)]⟩,
   ⟨b.entry+2387,2,[]⟩]

theorem relativeScope (e : Loaded l a) : Scoped os.profile a.b (relativeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2382) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 8) 8 from
        .inr (.inr (.inl (g.frameRead (d := 8) (by cases os <;> decide) (by decide)))))
    · exact (show writes os.profile a.b (cell os.profile a.b 8) 8 from
        .inr (.inl (g.frameWord (off := 8) (by cases os <;> decide) (by decide))))
  refine Scoped.cons (g.observed (d := 2387) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def acceptLog (p : Profile) (b : Buffers) (key : Share) :=
  keyLengthLog p b key ++ relativeLog p b

theorem acceptCost (p : Profile) (b : Buffers) (key : Share) :
    (acceptLog p b key).length ≤ 12 := by
  unfold acceptLog keyLengthLog
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem acceptRun (e : Loaded l a) (c : Children Cpu) {key : Share}
    (h : FlagsAt a s 2359 q mark) (someKey : q.share = some key) (params : q.params = some payload)
    (shape : (key.group = 29 ∧ key.count = 32) ∨ (key.group = 23 ∧ key.count = 65)) :
    ∃ t, Route engine os.profile a.b c ((acceptLog os.profile a.b key).map Observation.step) s t ∧
      Selected a t mark payload (.accept key) := by
  obtain ⟨u,pre,v⟩ := keyLengthRun e c h someKey params shape
  have f := v.exit
  have g := e.geometry
  have fit : 8 + 8 ≤ frame os.profile := by cases os <;> decide
  have can : writes os.profile a.b (cell os.profile a.b 8) 8 :=
    .inr (.inl (g.frameWord (off := 8) fit (by decide)))
  have addr : u.regs.rsp+8 = cell os.profile a.b 8 := by rw [f.sp];rfl
  have ptr : u.mem.readSize .q (u.regs.rsp+8) = a.b.start + BitVec.ofNat 64 key.offset := by
    rw [addr,read_word _ _ (g.frameFit (d := 8) fit),v.ptr]
  have p0 := f.pc
  have r0 := at_inst2382 (s := u) e f.frame f.live p0
  let w := inst2382 u
  obtain ⟨fr,mem⟩ := store_at (s := u) (t := w) (w := keyWord a.b (.accept key))
    e f.frame can (by rw [keyWord,← addr,← ptr,← v.base];rfl)
  have p1 : w.rip = a.b.entry+2387 := by
    change u.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2387 (s := w) e fr f.live p1
  have path : Path engine os.profile a.b (relativeLog os.profile a.b) u (inst2387 w) := by
    unfold relativeLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1] using r0.append r1
  have run := Route.block (c := c) path (relativeScope e)
  have target : w.rip+2+30 = a.b.entry+2419 := by rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+2419) = true :=
    (e.executable _ (g.site (d := 2419) (by rw [size os];decide))).2
  rw [inst2387,target,Cpu.setRipChecked,if_pos canon] at run
  have edit := Edit.word g fit mem
  have keep : Unpublished os.profile a.b (bytes u.mem) (bytes w.mem) :=
    fun a ok _ => edit.outside g fit a ok
  rw [acceptLog,List.map_append]
  refine ⟨_,pre.append run,⟨fr,f.live,rfl,f.sp,f.ambient,keptLocal g edit (by decide) f.bank⟩,
    v.outside.trans keep,?_,v.conn,v.tls,?_,v.group,v.length,?_⟩
  · obtain ⟨tail,data⟩ := v.data
    exact ⟨tail,data.preserved g keep⟩
  · change wordAt (bytes w.mem) _ = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  · exact ⟨(edit.atWord g (k := 80) (by cases os <;> decide) (by decide)).trans v.params.1,
      (edit.atWord g (k := 88) (by cases os <;> decide) (by decide)).trans v.params.2⟩

end Quic.OnClientHello.X86_64
