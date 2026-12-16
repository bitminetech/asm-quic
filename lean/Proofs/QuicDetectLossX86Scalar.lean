import Proofs.QuicDetectLossX86Memory
import Proofs.QuicHeapFreeX86Effect

namespace Quic.DetectLoss.Machine.X86_64

open X86 Quic.Baseline Quic.DetectLoss.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

set_option maxRecDepth 240000
set_option maxHeartbeats 95000000

def shift3 (s : Cpu) (dst : GPR) (k : ShiftKind) : Cpu :=
  let v := if k = .shl then (s.regs.get dst) <<< 3 else (s.regs.get dst) >>> 3
  let (cf, u) := s.undefBit
  let (ofl, u) := u.undefBit
  let (af, u) := u.undefBit
  write {u with flags := Flags.shiftFlags k .q (s.regs.get dst) v 3 cf ofl af s.flags} dst v

def shift7 (s : Cpu) (dst : GPR) (k : ShiftKind) : Cpu :=
  let v := if k = .shl then (s.regs.get dst) <<< 7 else (s.regs.get dst) >>> 7
  let (cf, u) := s.undefBit
  let (ofl, u) := u.undefBit
  let (af, u) := u.undefBit
  write {u with flags := Flags.shiftFlags k .q (s.regs.get dst) v 7 cf ofl af s.flags} dst v

def shift16 (s : Cpu) (dst : GPR) (k : ShiftKind) : Cpu :=
  let v := if k = .shl then (s.regs.get dst) <<< 16 else (s.regs.get dst) >>> 16
  let (cf, u) := s.undefBit
  let (ofl, u) := u.undefBit
  let (af, u) := u.undefBit
  write {u with flags := Flags.shiftFlags k .q (s.regs.get dst) v 16 cf ofl af s.flags} dst v

def shift24 (s : Cpu) (dst : GPR) (k : ShiftKind) : Cpu :=
  let v := if k = .shl then (s.regs.get dst) <<< 24 else (s.regs.get dst) >>> 24
  let (cf, u) := s.undefBit
  let (ofl, u) := u.undefBit
  let (af, u) := u.undefBit
  write {u with flags := Flags.shiftFlags k .q (s.regs.get dst) v 24 cf ofl af s.flags} dst v

/-- Balanced selection avoids reducing a linear chain of 172 cases for
    each register projection. Every listed site is proved against step below. -/
def scalar (base : Address) (s : Cpu) (off : Nat) : Cpu :=
  if off < 395 then
    if off < 171 then
      if off < 72 then
        if off < 23 then
          if off < 8 then
            if off < 2 then
              if off < 1 then
                if off = 0 then atPC base 1 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbx) else s
              else
                if off = 1 then atPC base 2 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbp) else s
            else
              if off < 4 then
                if off = 2 then atPC base 4 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r12) else s
              else
                if off < 6 then
                  if off = 4 then atPC base 6 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r13) else s
                else
                  if off = 6 then atPC base 8 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r14) else s
          else
            if off < 14 then
              if off < 10 then
                if off = 8 then atPC base 10 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r15) else s
              else
                if off = 10 then atPC base 14 (write (cmp s .q s.regs.rsp 120) .rsp (s.regs.rsp - 120)) else s
            else
              if off < 17 then
                if off = 14 then atPC base 17 (write s .r15 s.regs.rdi) else s
              else
                if off < 20 then
                  if off = 17 then atPC base 20 (write s .rbx (s.mem.readSize .q (s.regs.rsi))) else s
                else
                  if off = 20 then atPC base 23 (write (sum s s.regs.rbx s.regs.r15) .rbx (s.regs.rbx + s.regs.r15)) else s
        else
          if off < 45 then
            if off < 31 then
              if off < 27 then
                if off = 23 then atPC base 27 (write s .rbp (s.mem.readSize .q (s.regs.rsi + 8))) else s
              else
                if off = 27 then atPC base 31 (cmp s .q s.regs.rbp 2) else s
            else
              if off < 37 then
                if off = 31 then atPC base (if !s.flags.cf && !s.flags.zf then 689 else 37) s else s
              else
                if off < 40 then
                  if off = 37 then atPC base 40 (write s .rsi s.regs.rbp) else s
                else
                  if off = 40 then atPC base 45 (store s .q (s.regs.rsp + 48) s.regs.rsi) else s
          else
            if off < 60 then
              if off < 50 then
                if off = 45 then atPC base 50 (write s .rdi (s.regs.rsp + 48)) else s
              else
                if off < 55 then
                  if off = 50 then atPC base 55 (write s .rsi (s.regs.rsp + 56)) else s
                else
                  if off = 55 then { s with
                          regs := s.regs.set .rsp (s.regs.rsp - 8)
                          rip := base + (-4688#64)
                          mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 60) } else s
            else
              if off < 65 then
                if off = 60 then atPC base 65 (write s .rax (s.mem.readSize .q (s.regs.rsp + 56))) else s
              else
                if off < 69 then
                  if off = 65 then atPC base 69 (write s .rax (s.regs.rbx + s.regs.rax)) else s
                else
                  if off = 69 then atPC base 72 (write s .r12 s.regs.rax) else s
      else
        if off < 126 then
          if off < 101 then
            if off < 86 then
              if off < 81 then
                if off = 72 then atPC base 81 (store s .q (s.regs.r12 + 56) (-1)) else s
              else
                if off = 81 then atPC base 86 (write s .rax (s.mem.readSize .q (s.regs.r12 + 16))) else s
            else
              if off < 91 then
                if off = 86 then atPC base 91 (store s .q (s.regs.rsp + 16) s.regs.rax) else s
              else
                if off < 95 then
                  if off = 91 then atPC base 95 (cmp s .q s.regs.rax (-1)) else s
                else
                  if off = 95 then atPC base (if s.flags.zf then 685 else 101) s else s
          else
            if off < 118 then
              if off < 108 then
                if off = 101 then atPC base 108 (write s .rax (s.mem.readSize .q (s.regs.rbx + 2256))) else s
              else
                if off < 115 then
                  if off = 108 then atPC base 115 (write s .rcx (s.mem.readSize .q (s.regs.rbx + 2272))) else s
                else
                  if off = 115 then atPC base 118 (cmp s .q s.regs.rax s.regs.rcx) else s
            else
              if off < 120 then
                if off = 118 then atPC base (if !s.flags.cf && !s.flags.zf then 123 else 120) s else s
              else
                if off < 123 then
                  if off = 120 then atPC base 123 (write s .rax s.regs.rcx) else s
                else
                  if off = 123 then atPC base 126 (write s .r13 s.regs.rax) else s
        else
          if off < 144 then
            if off < 133 then
              if off < 130 then
                if off = 126 then atPC base 130 (shift3 s .r13 .shr) else s
              else
                if off = 130 then atPC base 133 (write (sum s s.regs.r13 s.regs.rax) .r13 (s.regs.r13 + s.regs.rax)) else s
            else
              if off < 135 then
                if off = 133 then atPC base (if !s.flags.cf then 144 else 135) s else s
              else
                if off < 142 then
                  if off = 135 then atPC base 142 (write s .r13 (-1)) else s
                else
                  if off = 142 then atPC base 171 s else s
          else
            if off < 159 then
              if off < 151 then
                if off = 144 then atPC base 151 (cmp s .q s.regs.r13 1000) else s
              else
                if off < 153 then
                  if off = 151 then atPC base (if !s.flags.cf && !s.flags.zf then 159 else 153) s else s
                else
                  if off = 153 then atPC base 159 (write s .r13 1000) else s
            else
              if off < 166 then
                if off = 159 then atPC base 166 (write s .rax (s.mem.readSize .q (s.regs.r15 + 208))) else s
              else
                if off < 169 then
                  if off = 166 then atPC base 169 (write (cmp s .q s.regs.rax s.regs.r13) .rax (s.regs.rax - s.regs.r13)) else s
                else
                  if off = 169 then atPC base (if !s.flags.cf then 178 else 171) s else s
    else
      if off < 303 then
        if off < 250 then
          if off < 209 then
            if off < 182 then
              if off < 178 then
                if off = 171 then atPC base 178 (write s .rax (-1)) else s
              else
                if off = 178 then atPC base 182 (store s .q (s.regs.rsp) s.regs.rax) else s
            else
              if off < 191 then
                if off = 182 then atPC base 191 (store s .q (s.regs.rsp + 24) 0) else s
              else
                if off < 200 then
                  if off = 191 then atPC base 200 (store s .q (s.regs.rsp + 8) 0) else s
                else
                  if off = 200 then atPC base 209 (store s .q (s.regs.rsp + 80) 0) else s
          else
            if off < 227 then
              if off < 218 then
                if off = 209 then atPC base 218 (store s .q (s.regs.rsp + 88) 0) else s
              else
                if off = 218 then atPC base 227 (store s .q (s.regs.rsp + 96) 0) else s
            else
              if off < 236 then
                if off = 227 then atPC base 236 (store s .q (s.regs.rsp + 72) 0) else s
              else
                if off < 244 then
                  if off = 236 then atPC base 244 (cmp s .q (s.mem.readSize .q (s.regs.rbx + 2216)) 0) else s
                else
                  if off = 244 then atPC base (if s.flags.zf then 636 else 250) s else s
        else
          if off < 275 then
            if off < 261 then
              if off < 257 then
                if off = 250 then atPC base 257 (write s .rax (s.mem.readSize .q (s.regs.rbx + 2200))) else s
              else
                if off = 257 then atPC base 261 (shift7 s .rax .shl) else s
            else
              if off < 268 then
                if off = 261 then atPC base 268 (write (sum s s.regs.rax (s.mem.readSize .q (s.regs.rbx + 2192))) .rax (s.regs.rax + (s.mem.readSize .q (s.regs.rbx + 2192)))) else s
              else
                if off < 271 then
                  if off = 268 then atPC base 271 (write (sum s s.regs.rax s.regs.r15) .rax (s.regs.rax + s.regs.r15)) else s
                else
                  if off = 271 then atPC base 275 (write s .rcx (s.mem.readSize .q (s.regs.rax + 16))) else s
          else
            if off < 286 then
              if off < 280 then
                if off = 275 then atPC base 280 (store s .q (s.regs.rsp + 72) s.regs.rcx) else s
              else
                if off < 283 then
                  if off = 280 then atPC base 283 (write s .rax (s.mem.readSize .q (s.regs.rax))) else s
                else
                  if off = 283 then atPC base 286 (write (sum s s.regs.rax s.regs.r15) .rax (s.regs.rax + s.regs.r15)) else s
            else
              if off < 291 then
                if off = 286 then atPC base 291 (store s .q (s.regs.rsp + 64) s.regs.rax) else s
              else
                if off < 296 then
                  if off = 291 then atPC base 296 (write s .rdi (s.mem.readSize .q (s.regs.rsp + 8))) else s
                else
                  if off = 296 then atPC base 303 (cmp s .q s.regs.rdi (s.mem.readSize .q (s.regs.rbx + 2216))) else s
      else
        if off < 356 then
          if off < 327 then
            if off < 314 then
              if off < 309 then
                if off = 303 then atPC base (if !s.flags.cf then 636 else 309) s else s
              else
                if off = 309 then atPC base 314 (store s .q (s.regs.rsp + 32) s.regs.rdi) else s
            else
              if off < 317 then
                if off = 314 then atPC base 317 (write s .rdi s.regs.rbx) else s
              else
                if off < 322 then
                  if off = 317 then atPC base 322 (write s .rsi (s.regs.rsp + 32)) else s
                else
                  if off = 322 then atPC base 327 (write s .rdx (s.regs.rsp + 40)) else s
          else
            if off < 340 then
              if off < 332 then
                if off = 327 then { s with
                        regs := s.regs.set .rsp (s.regs.rsp - 8)
                        rip := base + (-2768#64)
                        mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 332) } else s
              else
                if off < 337 then
                  if off = 332 then atPC base 337 (write s .rax (s.mem.readSize .q (s.regs.rsp + 40))) else s
                else
                  if off = 337 then atPC base 340 (write (sum s s.regs.rax s.regs.r15) .rax (s.regs.rax + s.regs.r15)) else s
            else
              if off < 345 then
                if off = 340 then atPC base 345 (store {s with flags := Flags.inc .q (s.mem.readSize .q (s.regs.rsp + 8)) s.flags} .q (s.regs.rsp + 8) ((s.mem.readSize .q (s.regs.rsp + 8)) + 1)) else s
              else
                if off < 349 then
                  if off = 345 then atPC base 349 (write s .rcx (s.mem.readSize .q (s.regs.rax + 16))) else s
                else
                  if off = 349 then atPC base 356 (logic s .q (s.regs.rcx &&& 16777216)) else s
        else
          if off < 374 then
            if off < 361 then
              if off < 358 then
                if off = 356 then atPC base (if s.flags.zf then 291 else 358) s else s
              else
                if off = 358 then atPC base 361 (write s .rdx s.regs.rcx) else s
            else
              if off < 365 then
                if off = 361 then atPC base 365 (shift16 s .rdx .shr) else s
              else
                if off < 371 then
                  if off = 365 then atPC base 371 (write (logic s .d (s.regs.rdx &&& 255)) .rdx (s.regs.rdx &&& 255)) else s
                else
                  if off = 371 then atPC base 374 (cmp s .q s.regs.rdx s.regs.rbp) else s
          else
            if off < 384 then
              if off < 376 then
                if off = 374 then atPC base (if !s.flags.zf then 291 else 376) s else s
              else
                if off < 379 then
                  if off = 376 then atPC base 379 (write s .rdx (s.mem.readSize .q (s.regs.rax))) else s
                else
                  if off = 379 then atPC base 384 (cmp s .q s.regs.rdx (s.mem.readSize .q (s.regs.rsp + 16))) else s
            else
              if off < 386 then
                if off = 384 then atPC base (if !s.flags.cf && !s.flags.zf then 291 else 386) s else s
              else
                if off < 390 then
                  if off = 386 then atPC base 390 (write s .r8 (s.mem.readSize .q (s.regs.rax + 8))) else s
                else
                  if off = 390 then atPC base 395 (write s .r9 (s.mem.readSize .q (s.regs.rsp + 16))) else s
  else
    if off < 550 then
      if off < 473 then
        if off < 431 then
          if off < 411 then
            if off < 402 then
              if off < 398 then
                if off = 395 then atPC base 398 (write (cmp s .q s.regs.r9 s.regs.rdx) .r9 (s.regs.r9 - s.regs.rdx)) else s
              else
                if off = 398 then atPC base 402 (cmp s .q s.regs.r9 3) else s
            else
              if off < 404 then
                if off = 402 then atPC base (if !s.flags.cf then 447 else 404) s else s
              else
                if off < 409 then
                  if off = 404 then atPC base 409 (cmp s .q (s.mem.readSize .q (s.regs.rsp)) (-1)) else s
                else
                  if off = 409 then atPC base (if s.flags.zf then 417 else 411) s else s
          else
            if off < 417 then
              if off < 415 then
                if off = 411 then atPC base 415 (cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp))) else s
              else
                if off = 415 then atPC base (if s.flags.cf || s.flags.zf then 447 else 417) s else s
            else
              if off < 420 then
                if off = 417 then atPC base 420 (write (sum s s.regs.r8 s.regs.r13) .r8 (s.regs.r8 + s.regs.r13)) else s
              else
                if off < 426 then
                  if off = 420 then atPC base (if s.flags.cf then 291 else 426) s else s
                else
                  if off = 426 then atPC base 431 (cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.r12 + 56))) else s
        else
          if off < 454 then
            if off < 442 then
              if off < 437 then
                if off = 431 then atPC base (if !s.flags.cf then 291 else 437) s else s
              else
                if off = 437 then atPC base 442 (store s .q (s.regs.r12 + 56) s.regs.r8) else s
            else
              if off < 447 then
                if off = 442 then atPC base 291 s else s
              else
                if off < 451 then
                  if off = 447 then atPC base 451 (shift24 s .rcx .shr) else s
                else
                  if off = 451 then atPC base 454 (logic s .b (s.regs.rcx &&& 4)) else s
          else
            if off < 463 then
              if off < 456 then
                if off = 454 then atPC base (if s.flags.zf then 468 else 456) s else s
              else
                if off < 461 then
                  if off = 456 then atPC base 461 (cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp + 24))) else s
                else
                  if off = 461 then atPC base (if s.flags.cf || s.flags.zf then 468 else 463) s else s
            else
              if off < 468 then
                if off = 463 then atPC base 468 (store s .q (s.regs.rsp + 24) s.regs.r8) else s
              else
                if off < 471 then
                  if off = 468 then atPC base 471 (logic s .b (s.regs.rcx &&& 2)) else s
                else
                  if off = 471 then atPC base (if s.flags.zf then 590 else 473) s else s
      else
        if off < 513 then
          if off < 494 then
            if off < 482 then
              if off < 480 then
                if off = 473 then atPC base 480 (cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rbx + 2288))) else s
              else
                if off = 480 then atPC base (if s.flags.cf || s.flags.zf then 590 else 482) s else s
            else
              if off < 487 then
                if off = 482 then atPC base 487 (write s .r9 (s.mem.readSize .q (s.regs.rsp + 64))) else s
              else
                if off < 492 then
                  if off = 487 then atPC base 492 (write s .r10 (s.mem.readSize .q (s.regs.rsp + 72))) else s
                else
                  if off = 492 then atPC base 494 (write (logic s .d 0) .rdx 0) else s
          else
            if off < 503 then
              if off < 497 then
                if off = 494 then atPC base 497 (logic s .q s.regs.r10) else s
              else
                if off < 499 then
                  if off = 497 then atPC base (if s.flags.zf then 527 else 499) s else s
                else
                  if off = 499 then atPC base 503 (write s .r11 (s.mem.readSize .q (s.regs.r9 + 8))) else s
            else
              if off < 506 then
                if off = 503 then atPC base 506 (cmp s .q s.regs.r11 s.regs.r8) else s
              else
                if off < 508 then
                  if off = 506 then atPC base (if !s.flags.cf then 527 else 508) s else s
                else
                  if off = 508 then atPC base 513 (logic s .b ((s.mem.readSize .b (s.regs.r9 + 16)) &&& 4)) else s
        else
          if off < 527 then
            if off < 518 then
              if off < 515 then
                if off = 513 then atPC base (if s.flags.zf then 518 else 515) s else s
              else
                if off = 515 then atPC base 518 (write s .rdx s.regs.r11) else s
            else
              if off < 522 then
                if off = 518 then atPC base 522 (write (sum s s.regs.r9 24) .r9 (s.regs.r9 + 24)) else s
              else
                if off < 525 then
                  if off = 522 then atPC base 525 (write {s with flags := Flags.dec .q s.regs.r10 s.flags} .r10 (s.regs.r10 - 1)) else s
                else
                  if off = 525 then atPC base 494 s else s
          else
            if off < 542 then
              if off < 532 then
                if off = 527 then atPC base 532 (store s .q (s.regs.rsp + 64) s.regs.r9) else s
              else
                if off < 537 then
                  if off = 532 then atPC base 537 (store s .q (s.regs.rsp + 72) s.regs.r10) else s
                else
                  if off = 537 then atPC base 542 (write s .r9 (s.mem.readSize .q (s.regs.rsp + 80))) else s
            else
              if off < 545 then
                if off = 542 then atPC base 545 (logic s .q s.regs.r9) else s
              else
                if off < 547 then
                  if off = 545 then atPC base (if s.flags.zf then 562 else 547) s else s
                else
                  if off = 547 then atPC base 550 (logic s .q s.regs.rdx) else s
    else
      if off < 636 then
        if off < 585 then
          if off < 565 then
            if off < 557 then
              if off < 552 then
                if off = 550 then atPC base (if s.flags.zf then 565 else 552) s else s
              else
                if off = 552 then atPC base 557 (write s .r9 (s.mem.readSize .q (s.regs.rsp + 88))) else s
            else
              if off < 560 then
                if off = 557 then atPC base 560 (cmp s .q s.regs.r9 s.regs.rdx) else s
              else
                if off < 562 then
                  if off = 560 then atPC base (if s.flags.zf then 565 else 562) s else s
                else
                  if off = 562 then atPC base 565 (write s .r9 s.regs.r8) else s
          else
            if off < 575 then
              if off < 570 then
                if off = 565 then atPC base 570 (store s .q (s.regs.rsp + 80) s.regs.r9) else s
              else
                if off = 570 then atPC base 575 (store s .q (s.regs.rsp + 88) s.regs.r8) else s
            else
              if off < 578 then
                if off = 575 then atPC base 578 (write (cmp s .q s.regs.r8 s.regs.r9) .r8 (s.regs.r8 - s.regs.r9)) else s
              else
                if off < 583 then
                  if off = 578 then atPC base 583 (cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp + 96))) else s
                else
                  if off = 583 then atPC base (if s.flags.cf || s.flags.zf then 590 else 585) s else s
        else
          if off < 604 then
            if off < 593 then
              if off < 590 then
                if off = 585 then atPC base 590 (store s .q (s.regs.rsp + 96) s.regs.r8) else s
              else
                if off = 590 then atPC base 593 (write s .rcx s.regs.rbx) else s
            else
              if off < 596 then
                if off = 593 then atPC base 596 (write (cmp s .q s.regs.rcx s.regs.r15) .rcx (s.regs.rcx - s.regs.r15)) else s
              else
                if off < 599 then
                  if off = 596 then atPC base 599 (write (cmp s .q s.regs.rax s.regs.r15) .rax (s.regs.rax - s.regs.r15)) else s
                else
                  if off = 599 then atPC base 604 (store s .q (s.regs.rsp + 32) s.regs.rcx) else s
          else
            if off < 621 then
              if off < 609 then
                if off = 604 then atPC base 609 (store s .q (s.regs.rsp + 40) s.regs.rax) else s
              else
                if off < 618 then
                  if off = 609 then atPC base 618 (store s .q (s.regs.rsp + 48) 0) else s
                else
                  if off = 618 then atPC base 621 (write s .rdi s.regs.r15) else s
            else
              if off < 626 then
                if off = 621 then atPC base 626 (write s .rsi (s.regs.rsp + 32)) else s
              else
                if off < 631 then
                  if off = 626 then { s with
                          regs := s.regs.set .rsp (s.regs.rsp - 8)
                          rip := base + (-2384#64)
                          mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 631) } else s
                else
                  if off = 631 then atPC base 291 s else s
      else
        if off < 685 then
          if off < 659 then
            if off < 644 then
              if off < 642 then
                if off = 636 then atPC base 642 (cmp s .q (s.mem.readSize .q (s.regs.rsp + 24)) 0) else s
              else
                if off = 642 then atPC base (if s.flags.zf then 664 else 644) s else s
            else
              if off < 647 then
                if off = 644 then atPC base 647 (write s .rdi s.regs.rbx) else s
              else
                if off < 652 then
                  if off = 647 then atPC base 652 (write s .rsi (s.regs.rsp + 24)) else s
                else
                  if off = 652 then atPC base 659 (write s .rdx (s.regs.r15 + 208)) else s
          else
            if off < 672 then
              if off < 664 then
                if off = 659 then { s with
                        regs := s.regs.set .rsp (s.regs.rsp - 8)
                        rip := base + 832
                        mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 664) } else s
              else
                if off < 670 then
                  if off = 664 then atPC base 670 (cmp s .q (s.mem.readSize .q (s.regs.rsp + 96)) 0) else s
                else
                  if off = 670 then atPC base (if s.flags.zf then 685 else 672) s else s
            else
              if off < 675 then
                if off = 672 then atPC base 675 (write s .rdi s.regs.rbx) else s
              else
                if off < 680 then
                  if off = 675 then atPC base 680 (write s .rsi (s.regs.rsp + 96)) else s
                else
                  if off = 680 then { s with
                          regs := s.regs.set .rsp (s.regs.rsp - 8)
                          rip := base + 2032
                          mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 685) } else s
        else
          if off < 700 then
            if off < 689 then
              if off < 687 then
                if off = 685 then atPC base 687 (write (logic s .d 0) .rax 0) else s
              else
                if off = 687 then atPC base 694 s else s
            else
              if off < 694 then
                if off = 689 then atPC base 694 (write s .rax 2) else s
              else
                if off < 698 then
                  if off = 694 then atPC base 698 (write (sum s s.regs.rsp 120) .rsp (s.regs.rsp + 120)) else s
                else
                  if off = 698 then atPC base 700 (write (write s .rsp (s.regs.rsp + 8)) .r15 (s.mem.readSize .q s.regs.rsp)) else s
          else
            if off < 706 then
              if off < 702 then
                if off = 700 then atPC base 702 (write (write s .rsp (s.regs.rsp + 8)) .r14 (s.mem.readSize .q s.regs.rsp)) else s
              else
                if off < 704 then
                  if off = 702 then atPC base 704 (write (write s .rsp (s.regs.rsp + 8)) .r13 (s.mem.readSize .q s.regs.rsp)) else s
                else
                  if off = 704 then atPC base 706 (write (write s .rsp (s.regs.rsp + 8)) .r12 (s.mem.readSize .q s.regs.rsp)) else s
            else
              if off < 707 then
                if off = 706 then atPC base 707 (write (write s .rsp (s.regs.rsp + 8)) .rbp (s.mem.readSize .q s.regs.rsp)) else s
              else
                if off < 708 then
                  if off = 707 then atPC base 708 (write (write s .rsp (s.regs.rsp + 8)) .rbx (s.mem.readSize .q s.regs.rsp)) else s
                else
                  if off = 708 then {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp} else s

private def listedInstr : Nat → Instr
  | 0 => ⟨.push .q (.reg .rbx), 1⟩
  | 1 => ⟨.push .q (.reg .rbp), 1⟩
  | 2 => ⟨.push .q (.reg .r12), 2⟩
  | 4 => ⟨.push .q (.reg .r13), 2⟩
  | 6 => ⟨.push .q (.reg .r14), 2⟩
  | 8 => ⟨.push .q (.reg .r15), 2⟩
  | 10 => ⟨.bin .sub .q (.reg .rsp) (.imm 120), 4⟩
  | 14 => ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 17 => ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 20 => ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | 23 => ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 27 => ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
  | 31 => ⟨.jcc .a 652, 6⟩
  | 37 => ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 40 => ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩
  | 45 => ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩
  | 50 => ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩
  | 55 => ⟨.call (.rel (-4748)), 5⟩
  | 60 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
  | 65 => ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  | 69 => ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | 72 => ⟨.mov .q (.mem {base := some .r12, disp := 56}) (.imm (-1)), 9⟩
  | 81 => ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 16}), 5⟩
  | 86 => ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
  | 91 => ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | 95 => ⟨.jcc .e 584, 6⟩
  | 101 => ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2256}), 7⟩
  | 108 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 2272}), 7⟩
  | 115 => ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
  | 118 => ⟨.jcc .a 3, 2⟩
  | 120 => ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩
  | 123 => ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩
  | 126 => ⟨.shift .shr .q (.reg .r13) (.imm8 3), 4⟩
  | 130 => ⟨.bin .add .q (.reg .r13) (.reg .rax), 3⟩
  | 133 => ⟨.jcc .ae 9, 2⟩
  | 135 => ⟨.mov .q (.reg .r13) (.imm (-1)), 7⟩
  | 142 => ⟨.jmp (.rel 27), 2⟩
  | 144 => ⟨.bin .cmp .q (.reg .r13) (.imm 1000), 7⟩
  | 151 => ⟨.jcc .a 6, 2⟩
  | 153 => ⟨.mov .d (.reg .r13) (.imm 1000), 6⟩
  | 159 => ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 208}), 7⟩
  | 166 => ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩
  | 169 => ⟨.jcc .ae 7, 2⟩
  | 171 => ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
  | 178 => ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | 182 => ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 9⟩
  | 191 => ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩
  | 200 => ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 0), 9⟩
  | 209 => ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 0), 9⟩
  | 218 => ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 0), 9⟩
  | 227 => ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 0), 9⟩
  | 236 => ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2216}) (.imm 0), 8⟩
  | 244 => ⟨.jcc .e 386, 6⟩
  | 250 => ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2200}), 7⟩
  | 257 => ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩
  | 261 => ⟨.bin .add .q (.reg .rax) (.mem {base := some .rbx, disp := 2192}), 7⟩
  | 268 => ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
  | 271 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 16}), 4⟩
  | 275 => ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩
  | 280 => ⟨.mov .q (.reg .rax) (.mem {base := some .rax}), 3⟩
  | 283 => ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
  | 286 => ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
  | 291 => ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 296 => ⟨.bin .cmp .q (.reg .rdi) (.mem {base := some .rbx, disp := 2216}), 7⟩
  | 303 => ⟨.jcc .ae 327, 6⟩
  | 309 => ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | 314 => ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 317 => ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 322 => ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
  | 327 => ⟨.call (.rel (-3100)), 5⟩
  | 332 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | 337 => ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
  | 340 => ⟨.un .inc .q (.mem {base := some .rsp, disp := 8}), 5⟩
  | 345 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 16}), 4⟩
  | 349 => ⟨.bin .test .q (.reg .rcx) (.imm 16777216), 7⟩
  | 356 => ⟨.jcc .e (-67), 2⟩
  | 358 => ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
  | 361 => ⟨.shift .shr .q (.reg .rdx) (.imm8 16), 4⟩
  | 365 => ⟨.bin .and .d (.reg .rdx) (.imm 255), 6⟩
  | 371 => ⟨.bin .cmp .q (.reg .rdx) (.reg .rbp), 3⟩
  | 374 => ⟨.jcc .ne (-85), 2⟩
  | 376 => ⟨.mov .q (.reg .rdx) (.mem {base := some .rax}), 3⟩
  | 379 => ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩
  | 384 => ⟨.jcc .a (-95), 2⟩
  | 386 => ⟨.mov .q (.reg .r8) (.mem {base := some .rax, disp := 8}), 4⟩
  | 390 => ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 16}), 5⟩
  | 395 => ⟨.bin .sub .q (.reg .r9) (.reg .rdx), 3⟩
  | 398 => ⟨.bin .cmp .q (.reg .r9) (.imm 3), 4⟩
  | 402 => ⟨.jcc .ae 43, 2⟩
  | 404 => ⟨.bin .cmp .q (.mem {base := some .rsp}) (.imm (-1)), 5⟩
  | 409 => ⟨.jcc .e 6, 2⟩
  | 411 => ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsp}), 4⟩
  | 415 => ⟨.jcc .be 30, 2⟩
  | 417 => ⟨.bin .add .q (.reg .r8) (.reg .r13), 3⟩
  | 420 => ⟨.jcc .b (-135), 6⟩
  | 426 => ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .r12, disp := 56}), 5⟩
  | 431 => ⟨.jcc .ae (-146), 6⟩
  | 437 => ⟨.mov .q (.mem {base := some .r12, disp := 56}) (.reg .r8), 5⟩
  | 442 => ⟨.jmp (.rel (-156)), 5⟩
  | 447 => ⟨.shift .shr .q (.reg .rcx) (.imm8 24), 4⟩
  | 451 => ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩
  | 454 => ⟨.jcc .e 12, 2⟩
  | 456 => ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsp, disp := 24}), 5⟩
  | 461 => ⟨.jcc .be 5, 2⟩
  | 463 => ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩
  | 468 => ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩
  | 471 => ⟨.jcc .e 117, 2⟩
  | 473 => ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rbx, disp := 2288}), 7⟩
  | 480 => ⟨.jcc .be 108, 2⟩
  | 482 => ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩
  | 487 => ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 72}), 5⟩
  | 492 => ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | 494 => ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
  | 497 => ⟨.jcc .e 28, 2⟩
  | 499 => ⟨.mov .q (.reg .r11) (.mem {base := some .r9, disp := 8}), 4⟩
  | 503 => ⟨.bin .cmp .q (.reg .r11) (.reg .r8), 3⟩
  | 506 => ⟨.jcc .ae 19, 2⟩
  | 508 => ⟨.bin .test .b (.mem {base := some .r9, disp := 16}) (.imm 4), 5⟩
  | 513 => ⟨.jcc .e 3, 2⟩
  | 515 => ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩
  | 518 => ⟨.bin .add .q (.reg .r9) (.imm 24), 4⟩
  | 522 => ⟨.un .dec .q (.reg .r10), 3⟩
  | 525 => ⟨.jmp (.rel (-33)), 2⟩
  | 527 => ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r9), 5⟩
  | 532 => ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r10), 5⟩
  | 537 => ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 80}), 5⟩
  | 542 => ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
  | 545 => ⟨.jcc .e 15, 2⟩
  | 547 => ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 550 => ⟨.jcc .e 13, 2⟩
  | 552 => ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 88}), 5⟩
  | 557 => ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩
  | 560 => ⟨.jcc .e 3, 2⟩
  | 562 => ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
  | 565 => ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r9), 5⟩
  | 570 => ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r8), 5⟩
  | 575 => ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩
  | 578 => ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsp, disp := 96}), 5⟩
  | 583 => ⟨.jcc .be 5, 2⟩
  | 585 => ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r8), 5⟩
  | 590 => ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩
  | 593 => ⟨.bin .sub .q (.reg .rcx) (.reg .r15), 3⟩
  | 596 => ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | 599 => ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩
  | 604 => ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
  | 609 => ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 0), 9⟩
  | 618 => ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 621 => ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 626 => ⟨.call (.rel (-3015)), 5⟩
  | 631 => ⟨.jmp (.rel (-345)), 5⟩
  | 636 => ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 6⟩
  | 642 => ⟨.jcc .e 20, 2⟩
  | 644 => ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 647 => ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
  | 652 => ⟨.lea .q .rdx {base := some .r15, disp := 208}, 7⟩
  | 659 => ⟨.call (.rel 168), 5⟩
  | 664 => ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 96}) (.imm 0), 6⟩
  | 670 => ⟨.jcc .e 13, 2⟩
  | 672 => ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 675 => ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩
  | 680 => ⟨.call (.rel 1347), 5⟩
  | 685 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 687 => ⟨.jmp (.rel 5), 2⟩
  | 689 => ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | 694 => ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩
  | 698 => ⟨.pop .q (.reg .r15), 2⟩
  | 700 => ⟨.pop .q (.reg .r14), 2⟩
  | 702 => ⟨.pop .q (.reg .r13), 2⟩
  | 704 => ⟨.pop .q (.reg .r12), 2⟩
  | 706 => ⟨.pop .q (.reg .rbp), 1⟩
  | 707 => ⟨.pop .q (.reg .rbx), 1⟩
  | _ => ⟨.ret, 1⟩

set_option maxRecDepth 240000
set_option maxHeartbeats 4500000 in
theorem decoded {off : Nat} (member : off ∈ x86Sites) :
    decode ((x86Image.drop off).take (width off)) = some (listedInstr off) := by
  have checked : ∀ i ∈ x86Sites, decode ((x86Image.drop i).take (width i)) = some (listedInstr i) :=
    by decide +kernel
  exact checked off member

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 95000000
set_option maxRecDepth 240000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (toSpace : canonical (base + (-4688#64)) = true)
    (toRecord : canonical (base + (-2768#64)) = true)
    (toRetire : canonical (base + (-2384#64)) = true)
    (toCC : canonical (base + 832) = true)
    (toPersistent : canonical (base + 2032) = true)
    (returning : off = 708 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have c689 : canonical (Quic.HeapFree.X86_64.addr base 689) = true := code 689 (by decide)
  have c685 : canonical (Quic.HeapFree.X86_64.addr base 685) = true := code 685 (by decide)
  have c123 : canonical (Quic.HeapFree.X86_64.addr base 123) = true := code 123 (by decide)
  have c144 : canonical (Quic.HeapFree.X86_64.addr base 144) = true := code 144 (by decide)
  have c171 : canonical (Quic.HeapFree.X86_64.addr base 171) = true := code 171 (by decide)
  have c159 : canonical (Quic.HeapFree.X86_64.addr base 159) = true := code 159 (by decide)
  have c178 : canonical (Quic.HeapFree.X86_64.addr base 178) = true := code 178 (by decide)
  have c636 : canonical (Quic.HeapFree.X86_64.addr base 636) = true := code 636 (by decide)
  have c291 : canonical (Quic.HeapFree.X86_64.addr base 291) = true := code 291 (by decide)
  have c447 : canonical (Quic.HeapFree.X86_64.addr base 447) = true := code 447 (by decide)
  have c417 : canonical (Quic.HeapFree.X86_64.addr base 417) = true := code 417 (by decide)
  have c468 : canonical (Quic.HeapFree.X86_64.addr base 468) = true := code 468 (by decide)
  have c590 : canonical (Quic.HeapFree.X86_64.addr base 590) = true := code 590 (by decide)
  have c527 : canonical (Quic.HeapFree.X86_64.addr base 527) = true := code 527 (by decide)
  have c518 : canonical (Quic.HeapFree.X86_64.addr base 518) = true := code 518 (by decide)
  have c494 : canonical (Quic.HeapFree.X86_64.addr base 494) = true := code 494 (by decide)
  have c562 : canonical (Quic.HeapFree.X86_64.addr base 562) = true := code 562 (by decide)
  have c565 : canonical (Quic.HeapFree.X86_64.addr base 565) = true := code 565 (by decide)
  have c664 : canonical (Quic.HeapFree.X86_64.addr base 664) = true := code 664 (by decide)
  have c694 : canonical (Quic.HeapFree.X86_64.addr base 694) = true := code 694 (by decide)
  have eq31 : Quic.HeapFree.X86_64.addr base 31 + 658#64 = Quic.HeapFree.X86_64.addr base 689 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq55 : Quic.HeapFree.X86_64.addr base 55 + (-4743#64) = base + (-4688#64) := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq95 : Quic.HeapFree.X86_64.addr base 95 + 590#64 = Quic.HeapFree.X86_64.addr base 685 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq118 : Quic.HeapFree.X86_64.addr base 118 + 5#64 = Quic.HeapFree.X86_64.addr base 123 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq133 : Quic.HeapFree.X86_64.addr base 133 + 11#64 = Quic.HeapFree.X86_64.addr base 144 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq142 : Quic.HeapFree.X86_64.addr base 142 + 29#64 = Quic.HeapFree.X86_64.addr base 171 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq151 : Quic.HeapFree.X86_64.addr base 151 + 8#64 = Quic.HeapFree.X86_64.addr base 159 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq169 : Quic.HeapFree.X86_64.addr base 169 + 9#64 = Quic.HeapFree.X86_64.addr base 178 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq244 : Quic.HeapFree.X86_64.addr base 244 + 392#64 = Quic.HeapFree.X86_64.addr base 636 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq303 : Quic.HeapFree.X86_64.addr base 303 + 333#64 = Quic.HeapFree.X86_64.addr base 636 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq327 : Quic.HeapFree.X86_64.addr base 327 + (-3095#64) = base + (-2768#64) := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq356 : Quic.HeapFree.X86_64.addr base 356 + (-65#64) = Quic.HeapFree.X86_64.addr base 291 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq374 : Quic.HeapFree.X86_64.addr base 374 + (-83#64) = Quic.HeapFree.X86_64.addr base 291 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq384 : Quic.HeapFree.X86_64.addr base 384 + (-93#64) = Quic.HeapFree.X86_64.addr base 291 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq402 : Quic.HeapFree.X86_64.addr base 402 + 45#64 = Quic.HeapFree.X86_64.addr base 447 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq409 : Quic.HeapFree.X86_64.addr base 409 + 8#64 = Quic.HeapFree.X86_64.addr base 417 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq415 : Quic.HeapFree.X86_64.addr base 415 + 32#64 = Quic.HeapFree.X86_64.addr base 447 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq420 : Quic.HeapFree.X86_64.addr base 420 + (-129#64) = Quic.HeapFree.X86_64.addr base 291 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq431 : Quic.HeapFree.X86_64.addr base 431 + (-140#64) = Quic.HeapFree.X86_64.addr base 291 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq442 : Quic.HeapFree.X86_64.addr base 442 + (-151#64) = Quic.HeapFree.X86_64.addr base 291 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq454 : Quic.HeapFree.X86_64.addr base 454 + 14#64 = Quic.HeapFree.X86_64.addr base 468 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq461 : Quic.HeapFree.X86_64.addr base 461 + 7#64 = Quic.HeapFree.X86_64.addr base 468 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq471 : Quic.HeapFree.X86_64.addr base 471 + 119#64 = Quic.HeapFree.X86_64.addr base 590 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq480 : Quic.HeapFree.X86_64.addr base 480 + 110#64 = Quic.HeapFree.X86_64.addr base 590 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq497 : Quic.HeapFree.X86_64.addr base 497 + 30#64 = Quic.HeapFree.X86_64.addr base 527 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq506 : Quic.HeapFree.X86_64.addr base 506 + 21#64 = Quic.HeapFree.X86_64.addr base 527 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq513 : Quic.HeapFree.X86_64.addr base 513 + 5#64 = Quic.HeapFree.X86_64.addr base 518 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq525 : Quic.HeapFree.X86_64.addr base 525 + (-31#64) = Quic.HeapFree.X86_64.addr base 494 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq545 : Quic.HeapFree.X86_64.addr base 545 + 17#64 = Quic.HeapFree.X86_64.addr base 562 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq550 : Quic.HeapFree.X86_64.addr base 550 + 15#64 = Quic.HeapFree.X86_64.addr base 565 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq560 : Quic.HeapFree.X86_64.addr base 560 + 5#64 = Quic.HeapFree.X86_64.addr base 565 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq583 : Quic.HeapFree.X86_64.addr base 583 + 7#64 = Quic.HeapFree.X86_64.addr base 590 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq626 : Quic.HeapFree.X86_64.addr base 626 + (-3010#64) = base + (-2384#64) := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq631 : Quic.HeapFree.X86_64.addr base 631 + (-340#64) = Quic.HeapFree.X86_64.addr base 291 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq642 : Quic.HeapFree.X86_64.addr base 642 + 22#64 = Quic.HeapFree.X86_64.addr base 664 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq659 : Quic.HeapFree.X86_64.addr base 659 + 173#64 = base + 832 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq670 : Quic.HeapFree.X86_64.addr base 670 + 15#64 = Quic.HeapFree.X86_64.addr base 685 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq680 : Quic.HeapFree.X86_64.addr base 680 + 1352#64 = base + 2032 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq687 : Quic.HeapFree.X86_64.addr base 687 + 7#64 = Quic.HeapFree.X86_64.addr base 694 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold listedInstr
    simp (config := {decide := true}) only [scalar, ↓reduceIte]
    simp [step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      shift3, shift7, shift16, shift24, Flags.shiftCount, Flags.addResult, Flags.subResult, pc, addr, c689, c685, c123, c144, c171, c159, c178, c636, c291, c447, c417, c468, c590, c527, c518, c494, c562, c565, c664, c694, eq31, eq55, eq95, eq118, eq133, eq142, eq151, eq169, eq244, eq303, eq327, eq356, eq374, eq384, eq402, eq409, eq415, eq420, eq431, eq442, eq454, eq461, eq471, eq480, eq497, eq506, eq513, eq525, eq545, eq550, eq560, eq583, eq626, eq631, eq642, eq659, eq670, eq680, eq687, toSpace, toRecord, toRetire, toCC, toPersistent, returning, allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp [c689, c685, c123, c144, c171, c159, c178, c636, c291, c447, c417, c468, c590, c527, c518, c494, c562, c565, c664, c694, eq31, eq55, eq95, eq118, eq133, eq142, eq151, eq169, eq244, eq303, eq327, eq356, eq374, eq384, eq402, eq409, eq415, eq420, eq431, eq442, eq454, eq461, eq471, eq480, eq497, eq506, eq513, eq525, eq545, eq550, eq560, eq583, eq626, eq631, eq642, eq659, eq670, eq680, eq687, toSpace, toRecord, toRetire, toCC, toPersistent])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc] at *; bv_omega)
  all_goals try (congr 1; unfold Quic.HeapFree.X86_64.addr; bv_omega)

  all_goals try (constructor; unfold Quic.HeapFree.X86_64.addr; bv_omega; exact live.symm)
  all_goals try simp only [live]
  all_goals try simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]

  all_goals
    simp [Quic.HeapFree.X86_64.addr] at c291 c494
    simp [c291,c494,toSpace,toRecord,toRetire,toCC,toPersistent,live]
  all_goals try (split <;> simp_all only [if_true,if_false,live])
  all_goals try rfl
  · intro bad
    have yes : canonical (base + 18446744073709546928#64) = true := toSpace
    exact Bool.noConfusion (bad.symm.trans yes)
  · intro bad
    have yes : canonical (base + 18446744073709548848#64) = true := toRecord
    exact Bool.noConfusion (bad.symm.trans yes)
  · intro bad
    have yes : canonical (base + 18446744073709549232#64) = true := toRetire
    exact Bool.noConfusion (bad.symm.trans yes)
  · intro bad
    have yes : canonical (base + 832#64) = true := toCC
    exact Bool.noConfusion (bad.symm.trans yes)
  · intro bad
    have yes : canonical (base + 2032#64) = true := toPersistent
    exact Bool.noConfusion (bad.symm.trans yes)

theorem scalarStep {base : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (toSpace : canonical (base + (-4688#64)) = true)
    (toRecord : canonical (base + (-2768#64)) = true)
    (toRetire : canonical (base + (-2384#64)) = true)
    (toCC : canonical (base + 832) = true)
    (toPersistent : canonical (base + 2032) = true)
    (returning : off = 708 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base events (scalar base s off) t) :
    Steps base (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code toSpace toRecord toRetire toCC toPersistent returning) tail

end Quic.DetectLoss.Machine.X86_64
