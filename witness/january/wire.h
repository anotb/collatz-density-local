/* One worker. Acknowledgements let the driver pause before a memory-heavy pass. */
#ifndef JANUARY_WIRE_H
#define JANUARY_WIRE_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

static void require(int ok) {
    if (!ok) {
        fputs("January witness computation failed\n", stderr);
        exit(1);
    }
}
static void start_binary(void) {
#ifdef _WIN32
    require(_setmode(_fileno(stdout), _O_BINARY) != -1);
    require(_setmode(_fileno(stdin), _O_BINARY) != -1);
#endif
}
static void ready(void) {
    require(fputc('.', stdout) != EOF && fflush(stdout) == 0 && getchar() == '+');
}
static void send_bytes(const void *v, size_t len) {
    require(fwrite(v, 1, len, stdout) == len);
}
static uint32_t read_word(void) {
    unsigned char b[4];
    require(fread(b,1,4,stdin)==4);
    return (uint32_t)b[0] | ((uint32_t)b[1]<<8) | ((uint32_t)b[2]<<16) | ((uint32_t)b[3]<<24);
}
static void put_word(unsigned char *b, uint32_t v) {
    b[0]=(unsigned char)v;
    b[1]=(unsigned char)(v>>8);
    b[2]=(unsigned char)(v>>16);
    b[3]=(unsigned char)(v>>24);
}
#endif
