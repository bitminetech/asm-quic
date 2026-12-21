import Proofs.QuicOnAckRISCV64Which

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def numberLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 192,fetchWidth (address b.entry 192) 192,[(.read,v,8)]⟩,
   ⟨address b.entry 196,fetchWidth (address b.entry 196) 196,[]⟩]

theorem numberScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (numberLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 192)
    (by change 192 + _ ≤ 752;have := (fw 192).2;omega) (fw 192).1 (singleAccess
      (x := (.read,v,8)) (.inl (data.first g)))) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by change 196 + _ ≤ 752;have := (fw 196).2;omega) (fw 196).1 noAccess) ?_
  exact .empty

def held (v n : Address) (row : Receipt) (z : Evidence) (k : SpaceID) (b : Buffers) :
    HistoryProbe.Held := ⟨row.number,v,n,row.info,z.flags,k.ptr b⟩

theorem startProbe (e : Loaded l a) (h : Walking l a q k m u z v n s 192)
    (data : RowData a.b u v row) (tag : HasWord s 7 row.info) :
    ∃ t, Path engine .linuxRV a.b (numberLog a.b v) s t ∧
      HistoryProbe.Cursor l a q (bytes a s) (held v n row z k a.b) t 198 0 := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.first g
  have fit := subvalid g.state hit
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 5 (v) := h.ptr
  have base0 : reg u0 .x5 = v := by
    change u0.regs.get? .x5 = some (v) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (v) 8 := ⟨by decide,data.aligned,.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (v) 8 = row.number :=
    (mappedWord fit rfl).trans ((h.sweep.bank.stateWord g hit).trans data.number)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 5) (dst := 28) (by decide +kernel)
    (inst192 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 0 rfl (v) (by simp;rfl) rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 192 u0 28 (row.number)
  change At (a := a) l u1 196 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 192,
    fetchWidth (address l.actualEntry 192) 192,[(.read,reg u0 .x5,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 28 (row.number) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 196) p1 (src := 0) (dst := 29) (by decide +kernel)
    (inst196 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u2 := regStep l.actualEntry 196 u1 29 (0)
  change At (a := a) l u2 198 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 196,
    fetchWidth (address l.actualEntry 196) 196,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 29 (0) := word_set (validReg _ (by decide)) _
  refine ⟨u2,r0.append r1,⟨p2,?_,?_,?_,?_,?_,?_,?_⟩,rfl,h1.regKeep (by decide),?_,?_,?_,?_,?_,h2⟩
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.ptr
  · exact h.left
  · exact tag
  · exact h.sweep.batch
  · exact h.sweep.selected

def seekLog (b : Buffers) (v : Address) (row : Receipt) (rs : List Range) :=
  numberLog b v ++ HistoryProbe.searchLog b row.number.toNat 0 rs

theorem seekScope (e : Loaded l a) (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    Scoped .linuxRV a.b (seekLog a.b v row rs) :=
  (numberScope e data).append (HistoryProbe.searchScope e _ ranges)

theorem seek (e : Loaded l a) (h : Walking l a q k m u z v n s 192)
    (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) (tag : HasWord s 7 row.info) :
    ∃ t, Path engine .linuxRV a.b (seekLog a.b v row rs) s t ∧
      Walking l a q k m u z v n t (if rs.any (·.contains row.number.toNat) then 226 else 266) ∧
      HasWord t 28 row.number ∧ HasWord t 7 row.info := by
  obtain ⟨u1,beg,cursor⟩ := startProbe e h data tag
  obtain ⟨t,_,path,done⟩ := HistoryProbe.search e (ranges.installed e.geometry h.sweep.bank) cursor
  have bank : Installed .linuxRV a.b u (bytes a t) (localSlots a q k m z) := by
    rw [done.mem]
    exact h.sweep.bank
  exact ⟨t,beg.append path,⟨⟨done.active,bank,done.flags,done.selected⟩,done.ptr,done.progress⟩,
    done.pn,done.info⟩

end Quic.OnAck.RISCV64
