import Proofs.QuicShellBindRISCV64Prepare
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {r : Report}

theorem args_only_linux (e : Loaded c l p s)
    (h : Positioned c p s u 124 r (some fd))
    (value : intAt c u (optPtr .linuxRV p) = 1) :
    ∃ t, Segment (engine c p env) p.ret u
        [cpu .bind .linuxRV p 124 2 .none,cpu .bind .linuxRV p 126 4 .none,cpu .bind .linuxRV p 130 2 .none,cpu .bind .linuxRV p 132 2 .none,cpu .bind .linuxRV p 134 2 .none,cpu .bind .linuxRV p 136 4 .none] t ∧
      Positioned c p s t 140 r (some fd) ∧
      intAt c t (optPtr .linuxRV p) = 1 ∧
      Ready c p t .kernel (.provider (ShellBind.only .linux fd)) := by
  let v46 := update p u 124 2 .x10 fd
  obtain ⟨run46,f46⟩ := step124 (env := env) e h.toAt fd (h.handle fd rfl)
  let v47 := update p v46 126 4 .x11 41
  obtain ⟨run47,f47⟩ := step126 (env := env) e f46
  let v48 := update p v47 130 2 .x12 26
  obtain ⟨run48,f48⟩ := step130 (env := env) e f47
  let v49 := update p v48 132 2 .x13 (optPtr .linuxRV p)
  obtain ⟨run49,f49⟩ := step132 (env := env) e f48 _ ((updateOther p v47 130 2 .x12 .x2 26 (by decide) (by decide) (by decide)).trans ((updateOther p v46 126 4 .x11 .x2 41 (by decide) (by decide) (by decide)).trans ((updateOther p u 124 2 .x10 .x2 fd (by decide) (by decide) (by decide)).trans h.sp)))
  let v50 := update p v49 134 2 .x14 4
  obtain ⟨run50,f50⟩ := step134 (env := env) e f49
  let v51 := update p v50 136 4 .x17 208
  obtain ⟨run51,f51⟩ := step136 (env := env) e f50
  have r9 := ((updateOther p v50 136 4 .x17 .x9 208 (by decide) (by decide) (by decide)).trans ((updateOther p v49 134 2 .x14 .x9 4 (by decide) (by decide) (by decide)).trans ((updateOther p v48 132 2 .x13 .x9 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v47 130 2 .x12 .x9 26 (by decide) (by decide) (by decide)).trans ((updateOther p v46 126 4 .x11 .x9 41 (by decide) (by decide) (by decide)).trans ((updateOther p u 124 2 .x10 .x9 fd (by decide) (by decide) (by decide)).trans h.ctx))))))
  have r18 := ((updateOther p v50 136 4 .x17 .x18 208 (by decide) (by decide) (by decide)).trans ((updateOther p v49 134 2 .x14 .x18 4 (by decide) (by decide) (by decide)).trans ((updateOther p v48 132 2 .x13 .x18 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v47 130 2 .x12 .x18 26 (by decide) (by decide) (by decide)).trans ((updateOther p v46 126 4 .x11 .x18 41 (by decide) (by decide) (by decide)).trans ((updateOther p u 124 2 .x10 .x18 fd (by decide) (by decide) (by decide)).trans h.input))))))
  have r19 := ((updateOther p v50 136 4 .x17 .x19 208 (by decide) (by decide) (by decide)).trans ((updateOther p v49 134 2 .x14 .x19 4 (by decide) (by decide) (by decide)).trans ((updateOther p v48 132 2 .x13 .x19 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v47 130 2 .x12 .x19 26 (by decide) (by decide) (by decide)).trans ((updateOther p v46 126 4 .x11 .x19 41 (by decide) (by decide) (by decide)).trans ((updateOther p u 124 2 .x10 .x19 fd (by decide) (by decide) (by decide)).trans h.output))))))
  have r20 := ((updateOther p v50 136 4 .x17 .x20 208 (by decide) (by decide) (by decide)).trans ((updateOther p v49 134 2 .x14 .x20 4 (by decide) (by decide) (by decide)).trans ((updateOther p v48 132 2 .x13 .x20 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v47 130 2 .x12 .x20 26 (by decide) (by decide) (by decide)).trans ((updateOther p v46 126 4 .x11 .x20 41 (by decide) (by decide) (by decide)).trans ((updateOther p u 124 2 .x10 .x20 fd (by decide) (by decide) (by decide)).trans (h.handle fd rfl)))))))
  have r10 := ((updateOther p v50 136 4 .x17 .x10 208 (by decide) (by decide) (by decide)).trans ((updateOther p v49 134 2 .x14 .x10 4 (by decide) (by decide) (by decide)).trans ((updateOther p v48 132 2 .x13 .x10 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v47 130 2 .x12 .x10 26 (by decide) (by decide) (by decide)).trans ((updateOther p v46 126 4 .x11 .x10 41 (by decide) (by decide) (by decide)).trans (updateHit p u 124 2 .x10 fd (by decide)))))))
  have r11 := ((updateOther p v50 136 4 .x17 .x11 208 (by decide) (by decide) (by decide)).trans ((updateOther p v49 134 2 .x14 .x11 4 (by decide) (by decide) (by decide)).trans ((updateOther p v48 132 2 .x13 .x11 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v47 130 2 .x12 .x11 26 (by decide) (by decide) (by decide)).trans (updateHit p v46 126 4 .x11 41 (by decide))))))
  have r12 := ((updateOther p v50 136 4 .x17 .x12 208 (by decide) (by decide) (by decide)).trans ((updateOther p v49 134 2 .x14 .x12 4 (by decide) (by decide) (by decide)).trans ((updateOther p v48 132 2 .x13 .x12 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans (updateHit p v47 130 2 .x12 26 (by decide)))))
  have r13 := ((updateOther p v50 136 4 .x17 .x13 208 (by decide) (by decide) (by decide)).trans ((updateOther p v49 134 2 .x14 .x13 4 (by decide) (by decide) (by decide)).trans (updateHit p v48 132 2 .x13 (optPtr .linuxRV p) (by decide))))
  have r14 := ((updateOther p v50 136 4 .x17 .x14 208 (by decide) (by decide) (by decide)).trans (updateHit p v49 134 2 .x14 4 (by decide)))
  have r17 := (updateHit p v50 136 4 .x17 208 (by decide))
  have pos : Positioned c p s v51 140 r (some fd) := by
    refine ⟨f51,r9,r18,r19,?_,h.draft⟩
    intro f hf
    cases hf
    exact r20
  have ptr : v51.regs.get? .x13 = some (optPtr .linuxRV p) := r13
  refine ⟨v51,(((((run46.append run47).append run48).append run49).append run50).append run51),pos,value,prepare e pos rfl rfl ?_ ?_⟩
  · simp only [Defined,ShellBind.only,ShellBind.buffer]
    erw [r17,r10,r11,r12,ptr,r14];simp
  · simp only [Arguments,ShellBind.only,ShellBind.buffer,args]
    erw [r17,r10,r11,r12,ptr,r14]
    exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,⟨rfl,e.geometry.room 152 4 (by decide) (by decide),value⟩,rfl⟩

theorem args_recv_linux (e : Loaded c l p s)
    (h : Positioned c p s u 152 r (some fd))
    (value : intAt c u (optPtr .linuxRV p) = 4194304) :
    ∃ t, Segment (engine c p env) p.ret u
        [cpu .bind .linuxRV p 152 2 .none,cpu .bind .linuxRV p 154 2 .none,cpu .bind .linuxRV p 156 2 .none,cpu .bind .linuxRV p 158 2 .none,cpu .bind .linuxRV p 160 2 .none,cpu .bind .linuxRV p 162 4 .none] t ∧
      Positioned c p s t 166 r (some fd) ∧
      intAt c t (optPtr .linuxRV p) = 4194304 ∧
      Ready c p t .kernel (.provider (ShellBind.buffer .linux fd true)) := by
  let v56 := update p u 152 2 .x10 fd
  obtain ⟨run56,f56⟩ := step152 (env := env) e h.toAt fd (h.handle fd rfl)
  let v57 := update p v56 154 2 .x11 1
  obtain ⟨run57,f57⟩ := step154 (env := env) e f56
  let v58 := update p v57 156 2 .x12 8
  obtain ⟨run58,f58⟩ := step156 (env := env) e f57
  let v59 := update p v58 158 2 .x13 (optPtr .linuxRV p)
  obtain ⟨run59,f59⟩ := step158 (env := env) e f58 _ ((updateOther p v57 156 2 .x12 .x2 8 (by decide) (by decide) (by decide)).trans ((updateOther p v56 154 2 .x11 .x2 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 152 2 .x10 .x2 fd (by decide) (by decide) (by decide)).trans h.sp)))
  let v60 := update p v59 160 2 .x14 4
  obtain ⟨run60,f60⟩ := step160 (env := env) e f59
  let v61 := update p v60 162 4 .x17 208
  obtain ⟨run61,f61⟩ := step162 (env := env) e f60
  have r9 := ((updateOther p v60 162 4 .x17 .x9 208 (by decide) (by decide) (by decide)).trans ((updateOther p v59 160 2 .x14 .x9 4 (by decide) (by decide) (by decide)).trans ((updateOther p v58 158 2 .x13 .x9 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v57 156 2 .x12 .x9 8 (by decide) (by decide) (by decide)).trans ((updateOther p v56 154 2 .x11 .x9 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 152 2 .x10 .x9 fd (by decide) (by decide) (by decide)).trans h.ctx))))))
  have r18 := ((updateOther p v60 162 4 .x17 .x18 208 (by decide) (by decide) (by decide)).trans ((updateOther p v59 160 2 .x14 .x18 4 (by decide) (by decide) (by decide)).trans ((updateOther p v58 158 2 .x13 .x18 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v57 156 2 .x12 .x18 8 (by decide) (by decide) (by decide)).trans ((updateOther p v56 154 2 .x11 .x18 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 152 2 .x10 .x18 fd (by decide) (by decide) (by decide)).trans h.input))))))
  have r19 := ((updateOther p v60 162 4 .x17 .x19 208 (by decide) (by decide) (by decide)).trans ((updateOther p v59 160 2 .x14 .x19 4 (by decide) (by decide) (by decide)).trans ((updateOther p v58 158 2 .x13 .x19 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v57 156 2 .x12 .x19 8 (by decide) (by decide) (by decide)).trans ((updateOther p v56 154 2 .x11 .x19 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 152 2 .x10 .x19 fd (by decide) (by decide) (by decide)).trans h.output))))))
  have r20 := ((updateOther p v60 162 4 .x17 .x20 208 (by decide) (by decide) (by decide)).trans ((updateOther p v59 160 2 .x14 .x20 4 (by decide) (by decide) (by decide)).trans ((updateOther p v58 158 2 .x13 .x20 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v57 156 2 .x12 .x20 8 (by decide) (by decide) (by decide)).trans ((updateOther p v56 154 2 .x11 .x20 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 152 2 .x10 .x20 fd (by decide) (by decide) (by decide)).trans (h.handle fd rfl)))))))
  have r10 := ((updateOther p v60 162 4 .x17 .x10 208 (by decide) (by decide) (by decide)).trans ((updateOther p v59 160 2 .x14 .x10 4 (by decide) (by decide) (by decide)).trans ((updateOther p v58 158 2 .x13 .x10 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v57 156 2 .x12 .x10 8 (by decide) (by decide) (by decide)).trans ((updateOther p v56 154 2 .x11 .x10 1 (by decide) (by decide) (by decide)).trans (updateHit p u 152 2 .x10 fd (by decide)))))))
  have r11 := ((updateOther p v60 162 4 .x17 .x11 208 (by decide) (by decide) (by decide)).trans ((updateOther p v59 160 2 .x14 .x11 4 (by decide) (by decide) (by decide)).trans ((updateOther p v58 158 2 .x13 .x11 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v57 156 2 .x12 .x11 8 (by decide) (by decide) (by decide)).trans (updateHit p v56 154 2 .x11 1 (by decide))))))
  have r12 := ((updateOther p v60 162 4 .x17 .x12 208 (by decide) (by decide) (by decide)).trans ((updateOther p v59 160 2 .x14 .x12 4 (by decide) (by decide) (by decide)).trans ((updateOther p v58 158 2 .x13 .x12 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans (updateHit p v57 156 2 .x12 8 (by decide)))))
  have r13 := ((updateOther p v60 162 4 .x17 .x13 208 (by decide) (by decide) (by decide)).trans ((updateOther p v59 160 2 .x14 .x13 4 (by decide) (by decide) (by decide)).trans (updateHit p v58 158 2 .x13 (optPtr .linuxRV p) (by decide))))
  have r14 := ((updateOther p v60 162 4 .x17 .x14 208 (by decide) (by decide) (by decide)).trans (updateHit p v59 160 2 .x14 4 (by decide)))
  have r17 := (updateHit p v60 162 4 .x17 208 (by decide))
  have pos : Positioned c p s v61 166 r (some fd) := by
    refine ⟨f61,r9,r18,r19,?_,h.draft⟩
    intro f hf
    cases hf
    exact r20
  have ptr : v61.regs.get? .x13 = some (optPtr .linuxRV p) := r13
  refine ⟨v61,(((((run56.append run57).append run58).append run59).append run60).append run61),pos,value,prepare e pos rfl rfl ?_ ?_⟩
  · simp only [Defined,ShellBind.only,ShellBind.buffer]
    erw [r17,r10,r11,r12,ptr,r14];simp
  · simp only [Arguments,ShellBind.only,ShellBind.buffer,args]
    erw [r17,r10,r11,r12,ptr,r14]
    exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,⟨rfl,e.geometry.room 152 4 (by decide) (by decide),value⟩,rfl⟩

theorem args_send_linux (e : Loaded c l p s)
    (h : Positioned c p s u 170 r (some fd))
    (value : intAt c u (optPtr .linuxRV p) = 4194304) :
    ∃ t, Segment (engine c p env) p.ret u
        [cpu .bind .linuxRV p 170 2 .none,cpu .bind .linuxRV p 172 2 .none,cpu .bind .linuxRV p 174 2 .none,cpu .bind .linuxRV p 176 2 .none,cpu .bind .linuxRV p 178 2 .none,cpu .bind .linuxRV p 180 4 .none] t ∧
      Positioned c p s t 184 r (some fd) ∧
      intAt c t (optPtr .linuxRV p) = 4194304 ∧
      Ready c p t .kernel (.provider (ShellBind.buffer .linux fd false)) := by
  let v63 := update p u 170 2 .x10 fd
  obtain ⟨run63,f63⟩ := step170 (env := env) e h.toAt fd (h.handle fd rfl)
  let v64 := update p v63 172 2 .x11 1
  obtain ⟨run64,f64⟩ := step172 (env := env) e f63
  let v65 := update p v64 174 2 .x12 7
  obtain ⟨run65,f65⟩ := step174 (env := env) e f64
  let v66 := update p v65 176 2 .x13 (optPtr .linuxRV p)
  obtain ⟨run66,f66⟩ := step176 (env := env) e f65 _ ((updateOther p v64 174 2 .x12 .x2 7 (by decide) (by decide) (by decide)).trans ((updateOther p v63 172 2 .x11 .x2 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 170 2 .x10 .x2 fd (by decide) (by decide) (by decide)).trans h.sp)))
  let v67 := update p v66 178 2 .x14 4
  obtain ⟨run67,f67⟩ := step178 (env := env) e f66
  let v68 := update p v67 180 4 .x17 208
  obtain ⟨run68,f68⟩ := step180 (env := env) e f67
  have r9 := ((updateOther p v67 180 4 .x17 .x9 208 (by decide) (by decide) (by decide)).trans ((updateOther p v66 178 2 .x14 .x9 4 (by decide) (by decide) (by decide)).trans ((updateOther p v65 176 2 .x13 .x9 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v64 174 2 .x12 .x9 7 (by decide) (by decide) (by decide)).trans ((updateOther p v63 172 2 .x11 .x9 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 170 2 .x10 .x9 fd (by decide) (by decide) (by decide)).trans h.ctx))))))
  have r18 := ((updateOther p v67 180 4 .x17 .x18 208 (by decide) (by decide) (by decide)).trans ((updateOther p v66 178 2 .x14 .x18 4 (by decide) (by decide) (by decide)).trans ((updateOther p v65 176 2 .x13 .x18 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v64 174 2 .x12 .x18 7 (by decide) (by decide) (by decide)).trans ((updateOther p v63 172 2 .x11 .x18 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 170 2 .x10 .x18 fd (by decide) (by decide) (by decide)).trans h.input))))))
  have r19 := ((updateOther p v67 180 4 .x17 .x19 208 (by decide) (by decide) (by decide)).trans ((updateOther p v66 178 2 .x14 .x19 4 (by decide) (by decide) (by decide)).trans ((updateOther p v65 176 2 .x13 .x19 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v64 174 2 .x12 .x19 7 (by decide) (by decide) (by decide)).trans ((updateOther p v63 172 2 .x11 .x19 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 170 2 .x10 .x19 fd (by decide) (by decide) (by decide)).trans h.output))))))
  have r20 := ((updateOther p v67 180 4 .x17 .x20 208 (by decide) (by decide) (by decide)).trans ((updateOther p v66 178 2 .x14 .x20 4 (by decide) (by decide) (by decide)).trans ((updateOther p v65 176 2 .x13 .x20 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v64 174 2 .x12 .x20 7 (by decide) (by decide) (by decide)).trans ((updateOther p v63 172 2 .x11 .x20 1 (by decide) (by decide) (by decide)).trans ((updateOther p u 170 2 .x10 .x20 fd (by decide) (by decide) (by decide)).trans (h.handle fd rfl)))))))
  have r10 := ((updateOther p v67 180 4 .x17 .x10 208 (by decide) (by decide) (by decide)).trans ((updateOther p v66 178 2 .x14 .x10 4 (by decide) (by decide) (by decide)).trans ((updateOther p v65 176 2 .x13 .x10 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v64 174 2 .x12 .x10 7 (by decide) (by decide) (by decide)).trans ((updateOther p v63 172 2 .x11 .x10 1 (by decide) (by decide) (by decide)).trans (updateHit p u 170 2 .x10 fd (by decide)))))))
  have r11 := ((updateOther p v67 180 4 .x17 .x11 208 (by decide) (by decide) (by decide)).trans ((updateOther p v66 178 2 .x14 .x11 4 (by decide) (by decide) (by decide)).trans ((updateOther p v65 176 2 .x13 .x11 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v64 174 2 .x12 .x11 7 (by decide) (by decide) (by decide)).trans (updateHit p v63 172 2 .x11 1 (by decide))))))
  have r12 := ((updateOther p v67 180 4 .x17 .x12 208 (by decide) (by decide) (by decide)).trans ((updateOther p v66 178 2 .x14 .x12 4 (by decide) (by decide) (by decide)).trans ((updateOther p v65 176 2 .x13 .x12 (optPtr .linuxRV p) (by decide) (by decide) (by decide)).trans (updateHit p v64 174 2 .x12 7 (by decide)))))
  have r13 := ((updateOther p v67 180 4 .x17 .x13 208 (by decide) (by decide) (by decide)).trans ((updateOther p v66 178 2 .x14 .x13 4 (by decide) (by decide) (by decide)).trans (updateHit p v65 176 2 .x13 (optPtr .linuxRV p) (by decide))))
  have r14 := ((updateOther p v67 180 4 .x17 .x14 208 (by decide) (by decide) (by decide)).trans (updateHit p v66 178 2 .x14 4 (by decide)))
  have r17 := (updateHit p v67 180 4 .x17 208 (by decide))
  have pos : Positioned c p s v68 184 r (some fd) := by
    refine ⟨f68,r9,r18,r19,?_,h.draft⟩
    intro f hf
    cases hf
    exact r20
  have ptr : v68.regs.get? .x13 = some (optPtr .linuxRV p) := r13
  refine ⟨v68,(((((run63.append run64).append run65).append run66).append run67).append run68),pos,value,prepare e pos rfl rfl ?_ ?_⟩
  · simp only [Defined,ShellBind.only,ShellBind.buffer]
    erw [r17,r10,r11,r12,ptr,r14];simp
  · simp only [Arguments,ShellBind.only,ShellBind.buffer,args]
    erw [r17,r10,r11,r12,ptr,r14]
    exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,⟨rfl,e.geometry.room 152 4 (by decide) (by decide),value⟩,rfl⟩


end Quic.ShellUDP.Bind.RISCV64.BindProof
